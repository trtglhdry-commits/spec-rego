# L033-recursion

The `recursion` compile stage: a dependency graph with one node per rule definition, an edge to every
definition of a rule set a `data` ref in it may read. An edge is definite when every segment meeting the
target's path is bound to the scalar written there (the segment itself, a variable bound to that
constant, or a free variable in a body, which iterates); otherwise it is a may-be edge, explained as
OPA explains it. The first definition on a cycle is reported, its definite cycle before a may-be one,
as `rego_recursion_error`. Where the modules stage's earlier check gives a different verdict, a stage
review sets it aside and this stage decides, after the locals stage as in OPA.
