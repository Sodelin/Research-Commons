# Verification

- Hand geometry and semialgebraic analysis: the finite-baseline-fiber argument, separating degree bound, calibrated tangent/alias counts, jet limit and sharp angular dependence, weighted tier-count grammar, and graph-to-cycle correspondence were independently reviewed. The functional-analytic arguments are not Lean-formalized.
- Exact finite code: two separate alias checks (rational signed fans and modular normalized-pair corroboration), the tight SCC and charge check, weighted incidence/count/coalescence replays, and the a8 slack and literal-cycle checks. No claim that observing a few cycle lengths establishes an eventual period: the residue lower certificate, smallest positive representative seeds and exact return pump are all required.
- Lean 4.19.0 checks the a7 integer-lattice equivalence and the a8 integer period/repair identities, including the finite translation of the adopted missing-slack list. It does not check the finite graphs from which the premises were derived, the actual geometry, or the calibrated identification theorem.

Run from this directory:

```sh
sha256sum -c SHA256SUMS
lean A7TightLattice.lean
lean A8ResidueArithmetic.lean
for f in verify-*.py; do python3 "$f"; done
for f in verify-*.js; do node --max-old-space-size=700 "$f"; done
```
