# Verification

- **Angle endpoints:** exact SymPy rational interval arithmetic for the entire lower cover, the contiguous upper cover (exterior cap and closed central-band concavity), and exact derivative signs plus tangent bounds at the upper stationary bracket. The upper result requires the whole-domain cover and the separate stationary check. Implicit-function, branch comparison and algebraic isolation are hand arguments. Lean checks the elementary coverage split only, not the derivative or interval calculation.
- **Unequal lattice cycles:** hand row/column constructions and necessary bounds. Node exact finite enumeration covers the reported low-radius two-extra cases, and independent literal witness generation checks the all-(b) band and upper bound for many parameters. This finite replay is not itself a universal proof. Lean isolates the integer budget inequalities.
- **Weighted (7{:}7):** hand tier simplification and complete finite signed incidence enumeration for the specified profiles. Modular full rank is a sufficient exact exclusion; lower-rank exclusions use BigInt row spans or closed hull membership. The specific nonseparated surviving witness, not the full census, is checked by Lean with no axioms.

Run with Python 3/SymPy, Node, and Lean 4.19.0 (6caaee842e94):

```sh
python verify-exact-lower-angle.py
python verify-exact-upper-angle.py
python verify-angle-stationary-bracket.py
node verify-asymmetric-two-extra.js
node verify-adjacent-all-b-ladder.js
node seven-seven/verify-7666-h1.js
node seven-seven/verify-7666-h34.js
node seven-seven/verify-7665.js
lean SevenSevenWitness.lean
lean UnequalCycleBudget.lean
```
