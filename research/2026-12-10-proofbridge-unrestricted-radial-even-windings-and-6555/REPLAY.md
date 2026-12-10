# Replay commands and boundaries

The following commands are independent scope checks, not Lean proofs of the complete theorems.

```sh
python verify-radial-quadrilaterals.py  # requires SymPy
python verify-radial-pentagon.py       # standard library, Bernstein interval certificate
node a2-verify.js
for a in 11 12 13 14 15 16; do A="$a" node a11-a16-winding-four-verify.js; done
node 6555-sole-zero-census.js > sole-zero.json
node 6555-sole-zero-rank.js sole-zero.json
node 6555-sole-nonzero-census.js > sole-nonzero.json
node 6555-sole-nonzero-rank.js sole-nonzero.json
node 6555-split-size-two-census.js > split-size2.json
node 6555-split-size-two-rank.js split-size2.json
node 6555-split-size-three-inside.js
lean EvenPentagonArithmetic.lean
```

Each label/rank checker compares the generated external chart JSON against its audited frozen chart array and checks all six projectively ordered Gardner normalizations. The m=4 runs check only the six displayed gap values. The hand even bound does not need a census. The Lean artifact checks only consequences of explicit integer/rational assumptions.
