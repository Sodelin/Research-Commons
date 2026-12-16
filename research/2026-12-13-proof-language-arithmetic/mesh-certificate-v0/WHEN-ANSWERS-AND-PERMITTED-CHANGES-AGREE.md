# When answers and permitted changes agree

Lean 4.19.0 (6caaee842e94), ordered replay. Both central claims have no additional Lean axiom dependencies.

- AnswerTransportEquivalence0552: for arbitrary states, a readout map, and directed permitted changes, compare predicates constant on readout fibers with predicates preserved forward by a change. These families coincide exactly when finite reflexive-transitive reachability equals same-readout equivalence. The two inclusions have separate converse proofs: one uses the current answer fiber, the other states reachable from a named start. The claim uses all predicates and forward preservation, not a claim of computability or finite formulas. Complete truth preservation would instead take symmetric connectivity, a separate interpretation discussed in hand exploration.
- ExpressivePreservation0555: a proposed predicate language presents precisely the properties preserved by a preorder, up to pointwise equivalence, exactly when it induces the same preorder and represents arbitrary intersections and arbitrary unions, empty cases included. Proof builds each principal reachable set as a represented intersection and each upward set as a represented union. There is no assumption of literal function equality or effective extraction.
- AnswerPreservationIntegration0555 checks both modules jointly over FoundationConsequence0552, compiling all three fresh over its verified 1,587-module closure (1,590 selected integration modules total, not full repository). Incremental shared root exit 0, log SHA-256 0fe92337f6c52159c99947cc9fd020fe1af835c99e375f386fd5a0f2e37c7540.
- The named-method comparison used four same-model, same-effort, fresh independent sessions with one varied opening line, then replicated with a new set of four in reverse launch order. Core agreement was robust across these eight outputs; that is not an account-level capacity or sampling-temperature measurement and does not establish method-level population differences.

```
5a788da2b37aba9c0b8a8be10e6ccebcc69f93193ac2f35a8c846ef2c5b88f3c  AnswerTransportEquivalence0552.lean
ae1887bdfbdfaf547c6bd84c3843e6427265c11901fd86b50abcaf7514df8440  ExpressivePreservation0555.lean
957bb73087b216a4e6f14b3002967591fea98c9354a1bd8eaa7df784f8074255  AnswerPreservationIntegration0555.lean
```
