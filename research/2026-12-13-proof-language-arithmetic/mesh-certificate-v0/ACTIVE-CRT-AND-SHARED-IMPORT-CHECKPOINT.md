# Canonical CRT and the shared import checkpoint

Lean 4.19.0 (6caaee842e94). The following six dependency sources at pinned public commit `b0cbffc9f7377c241f5a8e6a27d6ca5ad21700f1` matched the canonical clean replay bytes by Git blob object ID.

| Ordered module | Git blob |
|---|---|
| PairArithmetic | e6726c60f816c7334f18e77fa21949d6939e7907 |
| CertifiedCRTWitness | 1869d53230f36b5f6a6bed3791228e2644b77a5f |
| CertifiedCRTStack | 38f31510acdc61d4cf9bcd117b1d479302b470b6 |
| CertifiedTripleOwnership | d52b8d473bb79f74c7bb9a758fa434ab206d914a |
| CertifiedFiniteOwnership | e758bd21e1a1802a8869bd796298dcc6e8795c17 |
| CertifiedCoOwnerClean | c2102a8b17dad1249b172f8ff18daa95f0e8522d |

These six modules plus DeductiveCRTIntegration0530 compiled in a fresh temporary build (7/7). A separate fresh experiment with archival module-name shims and a probe compiled 9/9. Shims had one line each: import CertifiedCRTWitness rather than redeclaring its alternate witness implementation; import CertifiedCRTStack rather than redeclaring its alternate inventory implementation. The wrappers preserve existing canonical names and reuse canonical proofs, not the historical proof terms. Neither original archival copy was changed, replaced or included as active. The first six published modules already use the canonical path. In a local archive replay, importing both original inventory implementations reproduced a duplicate declaration (55 overlapping names); the two original witness variants produced a second conflict (28 overlapping names). This is not evidence of a duplicate import in canonical GitHub main.

ResearchCommonsIntegrated0535 jointly imports canonical CRT and ContextualReadoutIntegration0530 in the existing replay environment; the shared root compiled and checked the declared names. That combined build is not a full cold certificate of the entire published project. The larger clean integration replay is independent and ongoing.

```
72b149bfadb4c967f7f5d9c76f75a8813958edcf9873fcfac3f97af85052443d  DeductiveCRTIntegration0530.lean
4320e70330cb415a7e57c7b058a76d95c80cf26de339379d810bac5a4c9f1227  ResearchCommonsIntegrated0535.lean
```
