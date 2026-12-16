# Constructive exact representation and unique factor

For a deterministic transition and chosen observation, suppose a representation identifies exactly those states that agree on every finite continuation, and supplies an explicit representative for each encoded value. Lean verifies that the representative constructs the reduced transition and observation, that these maps are pointwise unique, and that any other exact representation with an explicit section has a unique pointwise factor to this one. No quotient axiom or choice is used by these three declarations. The representatives are inputs, not derived from semantic uniqueness. This does not prove shorter syntax, decidability, or full Lean client equivalence.

## Replay and scope
Lean 4.19.0 checked both modules; `#print axioms` reports none on all three theorems. The previous aggregate and these sources build together incrementally. No full archive build claim.
```
0b0d31c6e7648fd8cb07113ae2048287cdd57f6a2573748dabe366c672fff350  ExactSectionLanguage0705.lean
3f11ad70ae1d6a7647208a48be16fca11c0b62f5dfa0b6752815f6b0b494f075  ExactSectionFlatIntegration0705.lean
```
