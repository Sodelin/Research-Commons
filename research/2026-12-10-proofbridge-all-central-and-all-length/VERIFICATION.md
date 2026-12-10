# Verification

- `verify-all-central-odd-five.py`: exact SymPy polynomials and outward integer interval arithmetic, covering the full parameter locus, not sampling. Final report: 40 order exclusions, 4,846 invariant exclusions, 3,149 cofactor/quintic boxes, depth 25. The even-minor program separately checks the stated symbolic identity. The independent signed-triangle derivation checks the all-central odd determinant, strict turns and even quartic minor using a different integration formula. The cited degree-nine and diagonal-regular geometry are dependencies.
- `verify-sparse-midpoint-all-length.js`: exact witness replay for both reflections, 25,944 cases; the all-length construction and one-sided lower bound are hand arguments.
- `verify-full-radius34-midpoint.js`: exact graph regeneration and all potential inequalities at radii 3 and 4. The radius-5 stream (`verify-full-radius-five-midpoint.js`) independently reconstructs and checks 751,682 states and 10,025,947 transitions. The second radius-five implementation checks the literal signed-slot/partner successor alongside the packed successor at **every** state and checks each edge inequality through the literal transitions. State-space coverage is also proved by hand, while the finite certificate is executable integer arithmetic. Compared against full offset menus; no arbitrary-radius extrapolation.
- `AllLengthArithmetic.lean`: checks abstract potential telescoping, the integer radius-3/4/5 implications, the arithmetic of the one-sided budget conditional on its geometric hypotheses, and cross-ratio separation arithmetic. Its standard axioms are listed in the receipt. No claim of formalization of the finite graph generator, interval continuum, or geometry.

Run from this directory with Python 3 and SymPy 1.14, Node, and Lean 4.19.0 (commit 6caaee842e94):

```sh
python verify-all-central-odd-five.py
python verify-all-central-even-minor.py
python verify-independent-central-triangles.py
node verify-sparse-midpoint-all-length.js
node verify-full-radius34-midpoint.js
node verify-full-radius-five-midpoint.js
node verify-radius-five-literal-audit.js
lean AllLengthArithmetic.lean
```
