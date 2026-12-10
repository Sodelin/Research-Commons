# Lean receipt: exact dyadic gap factorization

Lean 4.19.0 (commit `6caaee842e94`), core only. Pinned binary was present and preflight succeeded; independently compiled `DyadicGap.lean` with exit 0. Source SHA-256 `8bf72025b068c1966acd85f71d2c5dbda9fecd923a851fe92090ddef91c1f4e3`. Recheck with `lean DyadicGap.lean`.

For integer-scaled nodes (2^0,dots,2^N), the formal result gives the full product of the gaps from the selected node (2^i), via `pairedProduct`. The triangular identities track the exponent after rescaling to dyadic nodes. This verifies the denominator arithmetic at all orders, not the analytic extrapolation, interpolation stability, or BV minimax argument. Supplementary hosted exact checks: 3,321 integer denominator identities and 357 divided-difference monomials, not required by the Lean proof.

```text
'ProofBridge.DyadicInterpolation.pairedProduct' depends on axioms: [propext, Quot.sound]
'ProofBridge.DyadicInterpolation.cumulativeExponent' depends on axioms: [propext, Quot.sound]
'ProofBridge.DyadicInterpolation.integerToDyadicExponent' depends on axioms: [propext, Quot.sound]
```
