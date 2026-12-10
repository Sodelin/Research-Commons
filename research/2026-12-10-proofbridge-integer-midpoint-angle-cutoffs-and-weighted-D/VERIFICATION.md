# Verification

- **Integer midpoint:** the geometric cut bookkeeping, local rules and connection to the older upper construction are hand proofs. The packed Node replay checks the integer potential on the fixed cut graph. The independent Python replay uses literal tuple BFS and synchronous Bellman–Ford. Neither samples radii or moment lengths. The included Lean checks verify the cap arithmetic, defect/resource implication, and radius-one arithmetic conditional on the geometric hypotheses.
- **Central angle classification:** exact Python/SymPy sources check the affine-regular even pencil (also reproduced by the independent signed-triangle replay), the whole-locus safe-flank integer interval enclosure, the continuum endpoint and connectedness inequalities, and the universal odd-seven interval/Taylor criterion. A distinct modular/Sylvester certificate is an alternative proof of the finite-exception statement and explicit transcendental example. Polynomial continuity/finiteness, the local inverse, and its obstruction are hand arguments. The two Lean modular checks verify coefficient-level coprimality witnesses for the supplied mod-71 remainders; they do not formalize the full irreducibility, analytic, or geometric arguments.
- **Weighted exclusion:** independent hand review of each count/profile. No new Lean or raw census claim for the weighted result.

Run with Python 3/SymPy 1.14, Node, and Lean 4.19.0 (commit 6caaee842e94):

```sh
node verify-uniform-midpoint.js
python verify-uniform-midpoint-independent.py
python verify-central-only-menu.py
python verify-central-only-independent.py
python verify-central-safe-angle-flanks-cached.py
python verify-central-six-obstruction-band.py
python verify-central-degree-seven.py
python verify-connected-angle-obstruction.py
python verify-universal-central-odd-seven.py
lean MidpointDefectArithmetic.lean
lean DegreeSevenModularArithmetic.lean
```

The cached safe-flank replay stores only shape-independent integer endpoint coefficients and exact powers of repeated dyadic intervals. It certifies the same inequalities and box counts as the original, independently executed author source `verify-central-safe-angle-flanks.py` (slower).
