# Verification boundaries

1. Hand proofs with independent review: reflection parity and sign tests; the tilted third direction eliminating the remaining analytic rank defect; fixed-cross-ratio collapse of four directions; annular embeddings, winding and cancellation budgets; and the interval checks for all-size explicit cycle words.
2. Finite exact replays: integer modular rank witnesses, independent signed-triangle differentiation, even/odd examples for the three-view tilt, genuine finite frontier potentials, exact weighted tier incidence and rank replays, and literal graph incidences. A nonzero minor modulo a prime certifies a nonzero integer numerator; a reported witness cutoff applies only to the sizes it explicitly checked. The code does not establish shape derivative, real chart, or annular topology by itself.
3. Lean 4.19.0 checks only the independent-row count and dimension floors, plus integer profile/cancellation arithmetic. The receipt lists the standard axioms used and no `sorryAx`. No Lean claim for the geometric rank theorems, topology, or finite search replays.

Run commands from this directory:

```sh
sha256sum -c SHA256SUMS
lean GenericMomentBudgets.lean
lean AnnularLedger.lean
for f in verify-*.py; do python3 "$f"; done
for f in verify-*.js; do node "$f"; done
```

The grid test requires SymPy. Other checks run with Python 3 or Node and require no network.
