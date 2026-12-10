# Exact replay commands

```sh
node gap-small-base.js
node gap-contraction-check.js
node gap-insertion-verify.js
node 6555-size-three-census.js > size-three.json
node 6555-size-three-label.js size-three.json
python verify-two-summary-triangle.py  # SymPy
lean GapAndHalfArithmetic.lean
```

The census writes its exact ordered role array to stdout and the checked counts to stderr. The labelled checker asserts equality with its embedded chart array before verifying the hand case counts. Geometry and winding proof steps are analytic; the Lean file checks only integer cutoff arithmetic and the at-most-N half-polygon vertex bound.
