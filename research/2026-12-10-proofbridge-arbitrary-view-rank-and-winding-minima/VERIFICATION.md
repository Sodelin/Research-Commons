# Verification boundaries

- **Hand geometry and analysis.** The arbitrary-menu rank is an analytic theorem. Support-line scaffolds, polynomial restriction matching, strict perturbation, and the normalization volume columns for two, three, and four or more views were independently checked. The two-view conditioning constant is sharp at the stated reflected witnesses and has no generic uniform angle claim. The observed local rank does not give global recovery.
- **Exact finite code.** The Python tests cover scaffold tile matrices, odd four-view ranks, and the normalized exceptional parity matrix. Node tests verify five-offset state graphs, no-witness budgets and physical incidence paths, and the Gardner grid and rank census. Independently rebuilt path-contraction transitions agree with the generated five-offset transitions. Finite no-witness runs have assigned bounds and are not substitutes for the all-length transfer arguments.
- **Lean.** The three units use Lean 4.19.0. They check the abstract implication from edge-potential inequalities to accepted-path score and integer arithmetic for row-count ceilings, repeated periods and the 40-residue repair. They do not formalize the concrete graph, directional moment geometry, annular topology, modular rank census, or all-length analytic theorem.

Run from this directory:

```sh
sha256sum -c SHA256SUMS
lean PotentialWalk.lean
lean FiveOffsetRayArithmetic.lean
lean A7ResidueArithmetic.lean
for f in verify-*.py; do python3 "$f"; done
for f in verify-*.js; do node --max-old-space-size=700 "$f"; done
```
