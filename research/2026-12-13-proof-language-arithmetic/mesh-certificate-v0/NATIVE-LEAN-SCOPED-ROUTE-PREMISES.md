# Native family routes with actual side premises

`family_route_general` instantiates a registered iff theorem's binders, applies either direction in Lean, and makes all unsatisfied arguments and side premises into real proof goals. It runs Lean's own bounded tactic routing with error recovery disabled; afterward it checks that the assigned proof has no unsolved metavariables and no transitive sorryAx among used constants before accepting the route. Registered declarations are still whitelist entries, not automatic semantic discovery.

Lean 4.19.0 verified a three-argument conditional bridge with an explicit equality premise, and a different two-argument bridge retrieved from imports. The conditional bridge succeeds when given the equality and source witness. The same query with an unavailable, deliberately false equality fails; the file separately proves the negative case and does not confuse search failure with a proof. The conditional/refusal proofs report no axioms; imported translation reports propext. The core is Lean source code and tactics, not an external kernel. Product-level registry schema, automation over arbitrary syntax, and proof discovery remain outside this checked slice.
```
261918345a1c76fa1b88e69a571d2b54a0213cb203e8df4f16de6f3428ab075e  FamilyGeneralRoute0808.lean
```
