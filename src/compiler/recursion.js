// L033-recursion: rules and functions that depend on themselves (DESIGN.md "Compile stages").
//
// The dependency graph has one node per rule definition and an edge from a definition to every definition
// of a rule set a `data` ref in it may read: the set at the ref's path, every set under a ref that stops
// above them, and the set a longer ref extends past. An edge is definite when every segment of the ref
// that meets the target's path is bound to the scalar written there: the segment itself, a variable the
// body binds to that constant, or a variable nothing binds in a body, which iterates over every key. A
// segment bound some other way (a variable bound from a document or an argument, a ref, a call, a
// composite holding a variable) makes the edge a may-be edge, explained as OPA explains it; a ground
// composite segment meets no rule segment at all. The first definition, in module file-name then source
// order, that lies on a cycle is reported, its definite cycle before a may-be one.
//
// The modules stage's own check (L004) runs before this stage and answers some of these programs with a
// shorter cycle, a may-be cycle where a definite one stands, or a cycle through a ground composite
// segment. Where its verdict is not this stage's, the review below sets it aside and this stage, after
// the locals stage as in OPA, gives the verdict.

import { onStageError } from '../core/compile.js';
import { CODES, RegoError } from '../core/errors.js';
import { defineStage } from '../core/registry.js';
import { refPathText, textOf } from '../core/text.js';
import { compareStrings, isNumber, keyOf } from '../core/value.js';

// A segment's identity as written: a number by its text (`p[1]` is not `p[1.0]`), any other scalar by value.
const segKey = (v) => (isNumber(v) ? `n:${v.text}` : keyOf(v));
const pathKey = (path) => path.map(segKey).join('/');
const isNode = (v) => v !== null && typeof v === 'object' && typeof v.kind === 'string';

// The modules in file-name order (`module-10.rego` before `module-2.rego`), as OPA sorts them.
const orderedModules = (program) => program.modules
  .map((mod, i) => [mod, `module-${i}.rego`])
  .sort((a, b) => compareStrings(a[1], b[1]))
  .map(([mod]) => mod);

// A rule's place: its package's path, its name, then the ground prefix of its head ref.
function rulePath(mod, rule) {
  const path = [...mod.package.path.map((s) => s.value), rule.ref.head.name];
  for (const seg of rule.ref.path) {
    if (seg.kind !== 'Scalar') break;
    path.push(seg.value);
  }
  return path;
}

// Every rule definition of the program (an `else` chain's links are definitions of their own), in
// definition order, each with its path and the definitions of its rule set.
function collectNodes(program) {
  const nodes = [];
  const sets = new Map();
  const add = (mod, rule) => {
    const path = rulePath(mod, rule);
    const node = { rule, path, edges: [], set: null };
    const key = pathKey(path);
    if (!sets.has(key)) sets.set(key, []);
    sets.get(key).push(node);
    node.set = sets.get(key);
    nodes.push(node);
    if (rule.else) add(mod, rule.else);
  };
  for (const mod of orderedModules(program)) for (const rule of mod.rules) add(mod, rule);
  return { nodes, sets: [...sets.values()] };
}

// Whether a term is ground: a scalar, or a composite of ground terms. A ground composite segment of a
// ref is no rule segment, which is always a scalar.
function isGround(term) {
  if (term.kind === 'Scalar') return true;
  if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') return term.items.every(isGround);
  if (term.kind === 'ObjectTerm') return term.entries.every(([k, v]) => isGround(k) && isGround(v));
  return false;
}

// The variable names a pattern binds.
function patternVars(term, out) {
  const stack = [term];
  while (stack.length > 0) {
    const inner = stack.pop();
    if (!isNode(inner)) continue;
    if (inner.kind === 'Var') out.push(inner.name);
    else if (inner.items) stack.push(...inner.items);
    else if (inner.entries) stack.push(...inner.entries.map(([, v]) => v));
  }
}

// Visits every node under `value`; a comprehension's, `every`'s and a logic literal's body is visited
// as a body, whatever surrounds it. `visit(node, inBody)` may answer false to skip a node's children.
function visitAll(value, inBody, visit) {
  if (Array.isArray(value)) {
    for (const item of value) visitAll(item, inBody, visit);
    return;
  }
  if (!isNode(value)) {
    if (value !== null && typeof value === 'object') {
      for (const field of Object.values(value)) visitAll(field, inBody, visit);
    }
    return;
  }
  if (visit(value, inBody) === false) return;
  for (const [field, child] of Object.entries(value)) {
    if (field === 'target' && value.kind === 'Call') continue;
    const body = field === 'body' || field === 'left' || field === 'right' ? true : inBody;
    visitAll(child, body, visit);
  }
}

const isAssignOrUnify = (node) => node.kind === 'Call'
  && (node.target?.name === 'assign' || node.target?.name === 'eq');

// What one definition binds: the variables bound to a constant, the variables bound some other way, and
// where a bound variable came from, for the may-be explanation. A variable nothing binds in a body
// iterates; a `some` variable does too, so neither is bound here.
function bindingsOf(node) {
  const consts = new Map();
  const bound = new Set();
  const origin = new Map();
  const links = [];
  const bindFrom = (name, term) => {
    bound.add(name);
    if (term.kind === 'Scalar') consts.set(name, term.value);
    else if (term.kind === 'Var') links.push([name, term.name]);
    else if (term.kind === 'Ref' || term.kind === 'Call') origin.set(name, ` (${name} comes from ${term.text})`);
  };
  for (const arg of node.rule.args ?? []) {
    const vars = [];
    patternVars(arg, vars);
    vars.forEach((name) => bound.add(name));
    if (arg.kind === 'Var') origin.set(arg.name, ` (${arg.name} is an argument of ${refPathText(node.path)})`);
  }
  visitAll(node.rule.body, true, (inner) => {
    if (isAssignOrUnify(inner) && inner.args.length === 2) {
      const [a, b] = inner.args;
      if (a.kind === 'Var') bindFrom(a.name, b);
      else if (b.kind === 'Var' && inner.target.name === 'eq') bindFrom(b.name, a);
      else {
        const vars = [];
        patternVars(a, vars);
        vars.forEach((name) => bound.add(name));
      }
    } else if (inner.kind === 'SomeIn' || inner.kind === 'Every') {
      const vars = [];
      if (inner.key) patternVars(inner.key, vars);
      patternVars(inner.value, vars);
      vars.forEach((name) => bound.add(name));
    } else if (inner.kind === 'Ref' && inner.head.name !== 'data') {
      for (const seg of inner.path) if (seg.kind === 'Var') bound.add(seg.name);
    }
    return true;
  });
  for (let again = true; again;) {
    again = false;
    for (const [name, other] of links) {
      if (!consts.has(name) && consts.has(other)) {
        consts.set(name, consts.get(other));
        again = true;
      }
    }
  }
  return { consts, bound, origin };
}

// The text of a ref cut to the target's depth: `data.test[x]` for a ref `data.test[x].q` meeting the
// rule `data.test.r`, and the whole ref when it stops above the target.
function refPrefixText(ref, depth) {
  let text = 'data';
  for (const seg of ref.path.slice(0, depth)) {
    text += seg.kind === 'Scalar' ? refPathText([seg.value]).slice(4) : `[${seg.text}]`;
  }
  return text;
}

// How a `data` ref meets one rule set's path: null when it cannot read it, else whether the meeting is
// only a may-be one and the segment bindings that would make it so.
function meetRef(ref, target, inBody, binds) {
  const bindings = [];
  const n = Math.min(ref.path.length, target.length);
  for (let i = 0; i < n; i += 1) {
    const seg = ref.path[i];
    if (seg.kind === 'Scalar' || (seg.kind === 'Var' && binds.consts.has(seg.name))) {
      const value = seg.kind === 'Scalar' ? seg.value : binds.consts.get(seg.name);
      if (segKey(value) !== segKey(target[i])) return null;
    } else if (isGround(seg)) {
      return null;
    } else if (seg.kind === 'Var' && inBody && !binds.bound.has(seg.name)) {
      // A free variable in a body iterates over every key, this rule's among them.
    } else {
      const note = seg.kind === 'Var' ? binds.origin.get(seg.name) ?? '' : '';
      bindings.push(`${seg.text} is ${textOf(target[i])}${note}`);
    }
  }
  return { may: bindings.length > 0, bindings };
}

function addEdge(from, to, may, explain) {
  const existing = from.edges.find((edge) => edge.to === to);
  if (existing === undefined) from.edges.push({ to, may, explain, owner: from });
  else if (existing.may && !may) {
    existing.may = false;
    existing.explain = null;
  }
}

// The edges of every definition: one for each `data` ref in it, to each definition of a set it may read.
function buildGraph(nodes, sets) {
  for (const node of nodes) {
    const binds = bindingsOf(node);
    const { rule } = node;
    const parts = [
      [rule.ref.path, false], [rule.args, false], [rule.key, false], [rule.value, false], [rule.body, true],
    ];
    for (const [part, inBody] of parts) {
      visitAll(part, inBody, (inner, body) => {
        if (inner.kind !== 'Ref' || inner.head.kind !== 'Var' || inner.head.name !== 'data') return true;
        for (const set of sets) {
          const meet = meetRef(inner, set[0].path, body, binds);
          if (meet === null) continue;
          const explain = meet.may
            ? `${refPrefixText(inner, set[0].path.length)} refers to ${refPathText(set[0].path)} if ${meet.bindings.join(' and ')}`
            : null;
          for (const target of set) addEdge(node, target, meet.may, explain);
        }
        return true;
      });
    }
  }
}

// A cycle from `start` back to itself over the edges `take` admits, as the definitions and edges of
// the cycle, or null. Edges are followed in the order the refs were written; a definition already
// searched without reaching `start` is not searched again.
function findCycle(start, take) {
  const dead = new Set();
  const search = (node, path, via) => {
    for (const edge of node.edges) {
      if (!take(edge)) continue;
      if (edge.to === start) return { cycle: [...path, start], edges: [...via, edge] };
      if (dead.has(edge.to) || path.includes(edge.to)) continue;
      const found = search(edge.to, [...path, edge.to], [...via, edge]);
      if (found !== null) return found;
    }
    dead.add(node);
    return null;
  };
  return search(start, [start], []);
}

function cycleMessage(start, found, may) {
  const ring = found.cycle.map((node) => refPathText(node.path)).join(' -> ');
  if (!may) return `rule ${refPathText(start.path)} is recursive: ${ring}`;
  const edge = found.edges.find((e) => e.may);
  const where = edge.owner === start ? '' : ` in ${refPathText(edge.owner.path)}`;
  const [head, ...rest] = edge.explain.split(' refers to ');
  return `rule ${refPathText(start.path)} may be recursive: ${ring} (${head}${where} refers to ${rest.join(' refers to ')})`;
}

// The first recursion error of the program: the first definition on a cycle, its definite cycle before
// a may-be one, or null.
function verdict(program) {
  const { nodes, sets } = collectNodes(program);
  buildGraph(nodes, sets);
  for (const node of nodes) {
    for (const may of [false, true]) {
      const found = findCycle(node, (edge) => may || !edge.may);
      if (found !== null) return { code: CODES.recursion, message: cycleMessage(node, found, may) };
    }
  }
  return null;
}

/** checkRecursion(program): the `recursion` stage: every cycle of the rule graph reported. */
export function checkRecursion(program) {
  const error = verdict(program);
  if (error !== null) throw new RegoError([error]);
}

defineStage('recursion', checkRecursion);

// The modules stage's check answers first; where its recursion verdict is not this stage's, set it
// aside so the stages between (the locals stage) still speak first, and this stage gives the verdict.
onStageError((name, error, program) => {
  if (name !== 'modules' || error?.code !== CODES.recursion || program.tree === null) return false;
  const own = verdict(program);
  return own === null || own.message !== error.message;
});
