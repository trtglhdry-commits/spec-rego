// L033-recursion: rules and functions that depend on themselves (DESIGN.md "Compile stages"). Expected
// outcomes are OPA v1.23.0's, first error only.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

function recursion(modules, message) {
  assert.throws(() => rego({ modules, query: 'x := 1' }), (err) => {
    assert.deepEqual([err.name, err.code, err.message], ['RegoError', 'rego_recursion_error', message]);
    return true;
  });
}

test('definite cycles of every length, reported at the first definition on one', () => {
  recursion(['package test\np := data.test.p\n'],
    'rule data.test.p is recursive: data.test.p -> data.test.p');
  recursion(['package test\np := data.test.q\nq := data.test.r\nr := data.test.s\ns := data.test.p\n'],
    'rule data.test.p is recursive: data.test.p -> data.test.q -> data.test.r -> data.test.s -> data.test.p');
  recursion(['package test\nf(x) := g(x)\ng(x) := h(x)\nh(x) := f(x)\n'],
    'rule data.test.f is recursive: data.test.f -> data.test.g -> data.test.h -> data.test.f');
  recursion(['package test\np := data.test\n'],
    'rule data.test.p is recursive: data.test.p -> data.test.p');
  recursion(['package test\np if { data.test[x] }\n'],
    'rule data.test.p is recursive: data.test.p -> data.test.p');
  recursion(['package test\np if { x := "p"; data.test[x] }\n'],
    'rule data.test.p is recursive: data.test.p -> data.test.p');
});

test('may-be cycles, explained as OPA explains them', () => {
  recursion(['package test\np := data.test[x]\n'],
    'rule data.test.p may be recursive: data.test.p -> data.test.p (data.test[x] refers to data.test.p if x is "p")');
  recursion(['package test\np := data.test.q\nq := data.test[x]\n'],
    'rule data.test.p may be recursive: data.test.p -> data.test.q -> data.test.p (data.test[x] in data.test.q refers to data.test.p if x is "p")');
  recursion(['package test\np := data.test[input.x]\n'],
    'rule data.test.p may be recursive: data.test.p -> data.test.p (data.test[input.x] refers to data.test.p if input.x is "p")');
  recursion(['package test\nf(x) := data.test[x]\n'],
    'rule data.test.f may be recursive: data.test.f -> data.test.f (data.test[x] refers to data.test.f if x is "f" (x is an argument of data.test.f))');
  recursion(['package test\np := [data.test[x], data.test.q]\nq := data.test.p\n'],
    'rule data.test.p is recursive: data.test.p -> data.test.q -> data.test.p');
});

test('no cycle, no error', () => {
  assert.equal(rego({ modules: ['package test\np := data.test[[1]]\nq := 1\n'], query: 'data.test.q' }),
    '[{"expressions":[{"text":"data.test.q","value":1}]}]');
  assert.equal(rego({ modules: ['package test\np := data.test.q\nq := 1\n'], query: 'data.test.p' }),
    '[{"expressions":[{"text":"data.test.p","value":1}]}]');
  assert.equal(rego({ modules: ['package test\np[1] := 1\nq := data.test.p[1.0]\n'], query: 'x := 1' }),
    '[{"bindings":{"x":1},"expressions":[{"text":"x := 1","value":true}]}]');
});
