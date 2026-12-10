# Verification and scope

- **Universal degree six:** analytic fan series and tangent-kernel proof, with exact rational symbolic checks of the even determinant, recurrence, and quartic–sextic obstruction. A separately implemented signed-triangle boundary derivative reproduces the identities. The earlier [universal odd-five certificate](https://github.com/Sodelin/Research-Commons/blob/7aeacd7e0f41b7fb752b1d20b24b9b439a4d7f7c/research/2026-12-10-proofbridge-all-central-and-all-length/all-central-odd-five-degree-eight.md) and [affine-reflection degree-six case](https://github.com/Sodelin/Research-Commons/blob/c03565fdc9accd827f4b31d33e3380b1d05a1809/research/2026-12-10-proofbridge-sharp-hexagons-BBBD-and-three-extra-band/diagonal-hexagon-cutoff.md) remain explicit dependencies.
- **Example and ambiguity:** exact root and invariant checks for the untied example, and exact area, second moment, and projected multisets for the three-ray family. The moment-to-profile implication is a hand argument.
- **Projective angles:** a tightened integer interval replay certifies all odd quartets inside (3/2,3). The proof for larger cyclic ratio greater than 3 excludes the regular symmetry obstruction at exactly 4; it does not classify the remaining range.
- **Weighted 6:7:** [eight rank/count subproofs](DDDD/README.md) and one [exact finite necessary-incidence replay](DDDD/DDDD-same-plane-replay.js), independently checked. Every surviving equality partition in that subcase contradicts the mass equalities.
- **Lean 4.19.0, commit 6caaee842e94:** verifies the rational quartet table, conjugate cross-ratio separation, and isolated integer inventory bounds for the weighted proof. The geometric proof, interval analysis, and symbolic moment calculations are not Lean-formalized.

Replay from this directory with Python 3 and SymPy 1.14:

```sh
python verify-central-even-six.py
python verify-independent-even-six.py
python verify-nonregular-degree-six-witness.py
python verify-three-ray-profile-ambiguity.py
python verify-odd-cross-ratios-three.py
node DDDD/DDDD-same-plane-replay.js
lean ProjectiveAngleArithmetic.lean
lean FourDInventoryArithmetic.lean
```
