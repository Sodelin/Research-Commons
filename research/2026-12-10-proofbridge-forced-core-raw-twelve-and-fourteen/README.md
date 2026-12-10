# Any fifth raw twelfth or fourteenth moment repairs the fixed quartic

For the explicit quartic and its old exact profiles in the directions (x,y,2x+y,-x+2y), **one** raw 12th moment or **one** raw 14th moment along **any** distinct fifth direction determines the target up to null sets among all measurable competitors. This strengthens the [previous partial angular recovery](https://github.com/Sodelin/Research-Commons/tree/978c488a3d5bfcb7fb9194fad81e6b68edf71de4/research/2026-12-10-proofbridge-quartic-higher-moments-and-obstruction) and is compatible with the earlier polynomial-only obstruction for raw degree 12. The step score from the two old axial profiles makes any possible disagreement vanish in the square and corner regions where the global polynomial sign test can fail. Positive multipliers then separate all remaining active arms.

- [Full hand proof](forced-core-twelfth-fourteenth-repair.md).
- `node forced-core-twelfth-fourteenth-repair-replay.js`: exact rational Bernstein verification for the two positive arm boxes in every normalized slope. At degree 12 the certificates use 3/5 nodes, and degree 14 uses 9/19. Both also passed independent exact replay.
- `lean ForcedQuarticCore.lean` under pinned Lean 4.19.0 (commit `6caaee842e94`): verifies the integer scaled root bracket, gradient sign implication, quarter-turn coordinate identity, and finite pointwise step-sign/saturation logic. It does **not** verify convex support geometry, integration, or the Bernstein argument.

This concerns a fixed explicit target, not universal Gardner 2.8. It neither proves nor disproves measurable uniqueness at orders 16 or above.
