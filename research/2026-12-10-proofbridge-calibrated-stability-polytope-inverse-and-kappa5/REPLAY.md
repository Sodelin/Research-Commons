# Exact replay commands

```sh
node two-winding-return-verify.js
node --expose-gc --max-old-space-size=350 kappa5-small-base.js
node 5555-zero-census.js > zero.json
node 5555-zero-rank.js zero.json
node 5555-size-two-census.js > size-two.json
node 5555-size-two-rank.js size-two.json
node 5555-size-five-verify.js
lean WindingFiveArithmetic.lean
```

The rank checkers take the ordered role arrays and require exact agreement with their embedded charts. The size-five replay finds no feasible positive-weight chart and needs no rank phase. The Lean file covers only integer parity/excess updates, not the hand graph exclusions or proofs above.
