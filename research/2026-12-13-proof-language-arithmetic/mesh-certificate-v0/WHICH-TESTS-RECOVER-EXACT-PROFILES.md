# Which tests recover exact profiles?

Positive single-conclusion rules determine the intersection completion of realized reports, not necessarily the realized reports themselves. An alternative-conclusion rule has the form: whenever an admitted report contains every premise, it contains at least one of the listed alternatives. This archive allows arbitrary proposition-valued collections of premises and alternatives, including empty collections.

For a candidate report q, take all of q as premises and its pointwise negation as alternatives. The rule holds classically exactly when no admitted report agrees pointwise with q. One direction needs no axioms: an exact realization could not contain any alternative. Constructively, absence is exactly failure of reverse inclusion for every admitted superset; when membership in q is stable under double negation, absence additionally gives double-negated existence of a positive alternative. Actual positive witness extraction in full generality is not claimed: the converse uses Lean's classical principles. Equivalent reports are compared pointwise, not by assuming extensional equality of predicates. Two families have the same rules iff they realize the same reports up to this pointwise equivalence. The realization-to-rules direction uses no axioms.

Verified with Lean 4.19.0 (6caaee842e94), exit 0 on both the standalone module and the active import umbrella. The three constructive lemmas and the realization-to-rules direction report no axioms. The unrestricted classical equivalence reports propext, Classical.choice, and Quot.sound, and no sorryAx. This is a cache-backed incremental replay with 1,592 active modules (1,541 from the previously clean-built base, 51 incremental); it is not a cold build of the archive. Finite expressibility, effective recovery and a decision procedure are distinct and are not established by this theorem. Finite-only alternatives do not enter this formal receipt.
```
802a1af635782bf7731c7bff89c2b76ae923fada532e557aa9559ee516421fe3  MultiConclusionProfiles0603.lean
c720f48a9eef1ded37342822a0a01b1b87fd7cfef1d937c338dd59c4a1f9cbcc  MultiConclusionIntegration0603.lean
```
