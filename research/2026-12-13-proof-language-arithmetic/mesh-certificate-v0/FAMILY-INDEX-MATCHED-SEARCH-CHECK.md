# Matched family-index check on three goals

Lean 4.19.0, same import, 200,000 heartbeats per theorem. These are three selected pilot goals, not a blinded or representative human retrieval benchmark.

| Question | Plain exact? | Verified route |
|---|---|---|
| Known closed rewrite/binary equivalence | Found LabBits.binaryB | Lean accepted |
| Closed instances versus refused open statement | Found proof_and_refusal | Lean accepted |
| Carry arbitrary closed associativity into binary equality | Did not close | Shared indexed route plus existing associativity theorem passed |

A strengthened ordinary workflow also passed the third goal after applying LabBits.binaryB.mp and running exact? on the remaining goal. Thus the benefit so far is identifying a useful bridge, not proving something unavailable to ordinary Lean. In a diagnostic-only separate file, standalone apply? suggested that bridge and returned process exit 0, but the declaration warned that it used sorry and its axioms included sorryAx. That diagnostic is **not** counted as a verified success. Published source tests plain exact? failure using fail_if_success and then discharges each goal without an admitted step. No speed or general advantage claim.

Next measure whether the family tags actually help a fresh reader or automatic retrieval choose the bridge on an unseen case without leaking its name, against the same evidence, ordinary Lean search and an explicit no-sorry criterion.
```
c896bd479d67879afdb8efa56ad5aa0b44d0e6e0ff8f481fe83725e308906eeb  FamilyRouteAudit0755.lean
```
