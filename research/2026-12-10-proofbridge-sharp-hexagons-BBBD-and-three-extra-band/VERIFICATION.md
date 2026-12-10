# Verification layers

- **Hexagon theorem:** hand proof checked independently. The accompanying Python/SymPy replay checks exact determinant formulas, exceptional roots, projective obstructions, and the exhibited cubic perturbation coefficients. A second independently implemented replay differentiates signed triangle integrals, rather than reusing the boundary-gradient implementation. It checks the determinant, null witnesses, even minors, regular quartic, and sextic.
- **Weighted BBBD:** hand exclusions for surplus one and rank two, and an independently audited hand reduction to an exact finite exhaustion at rank one. The Node script uses integer arithmetic and standard library only. Each possible equality type is considered without assuming integral physical masses. The rank-one replay output is 21147 / 6184 / 34 / 34 / 0 in the order shown by the script.
- **Cycle theorem:** hand proof for the universal upper bounds and witness. Separate JavaScript and Python replays check explicit witnesses (9,702 across both reflections and 3,160 with the positive extreme, respectively); the finite checks do not prove the upper bound.
- **Lean 4.19.0 (commit 6caaee842e94):** `DiagonalProjectiveChecks.lean` and `BBBDProjectedTypes.lean` kernel-check only the explicitly encoded integer projective tables and inequalities. Their checked statements report no axioms. `MidpointK3Construction.lean` checks general integer endpoint, interval order, shifted-gap and count arithmetic using `omega` (standard Lean axioms listed in the log, no `sorry`). None of these isolated kernel receipts replaces a geometric or analytic proof.

Run from this directory:

```sh
python verify_diagonal_hexagon_cutoff.py
python verify_signed_triangle_hexagon.py
node BBBD-rank-one-large-count-replay.js
node verify_three_extra_midpoint.js
python verify_k3_midpoint.py
lean DiagonalProjectiveChecks.lean
lean BBBDProjectedTypes.lean
lean MidpointK3Construction.lean
```

Python verification used SymPy 1.14.0. The status of work beyond the stated models is unchanged.
