# Gap-thirteen winding-six minimum is exactly 92

For offsets `{0,1,13,14,15}` and signed profile `(78,-84,0,6,0)`, a simple connected alternating cycle needs exactly **92 rows**. See the [proof and exact template accounting](proofbridge-2026-12-10-2000-five-offset-gap13-exact-README.md) and the [exceptional C5 appendix](proofbridge-2026-12-10-1945-five-offset-gap13-C5-adjacent-pilot-README.md). The corresponding general hand prerequisites and earlier row-frontier files are pinned in the [gap-11 packet](https://github.com/Sodelin/Research-Commons/tree/79ff82e68d79998ae44b02fe95c1ffd56a2cd4ae/research/2026-12-10-proofbridge-cap-free-simplex-quartic-and-winding-six) (ordinary pair pruning, three-mark pruning, and exceptional C6 including two-up), and the annular embedding, local-screen dependencies, and earlier exact finite replay are pinned in the [gap-12 packet](https://github.com/Sodelin/Research-Commons/tree/978c488a3d5bfcb7fb9194fad81e6b68edf71de4/research/2026-12-10-proofbridge-exact-gap-twelve-winding-six). Filenames have frozen date prefixes.

Reproduce with Node 24 (no external dependencies). In separate processes run:
```sh
node --expose-gc --max-old-space-size=440 proofbridge-2026-12-10-2000-five-offset-gap13-ordinary-C5-adjacent.js
node --expose-gc --max-old-space-size=440 proofbridge-2026-12-10-1945-five-offset-gap13-C5-adjacent-pilot.js
node --expose-gc --max-old-space-size=350 proofbridge-2026-12-10-2000-five-offset-gap13-exceptional-C6.js
```
Require the final closing summaries: 716 ordinary C5 negatives, 1,516 exceptional C5 negatives, and eight cap-free exceptional C6 exclusions (the two other C6 cases are excluded by the all-gap two-up proof). The finite replay also verifies a literal 92-row upper witness. These are hand reductions and exact integer computations, not a Lean formalization. No eventual winding-six formula or larger-gap result is claimed.
