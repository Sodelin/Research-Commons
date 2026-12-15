# Piecewise exact calculus and executable cutoff plans

Five modules independently replayed in Lean 4.19.0. All 21 named probes report no axiom dependencies.

- `PiecewiseCheckedQuotient` runs the explicit chart construction on every verified rational quotient leaf and combines arbitrary finite strict seam trees. Only matching primitive endpoint values are required at each seam. The derivative readings may differ there; the verified kink has slope readings 0 and 1 at the joint and integral 1. Whole-span exact represented integration needs no separate convergence or endpoint law. No global chart roster or differentiability at a kink is asserted.
- `PrimitiveIncrementUniqueness0950` proves that any two exact rational formulas for the same ordinary integrable graph give the same increment. One common initial primitive value then fixes the full rational primitive on the window, including re-encodings of its starting endpoint.
- `LedgerOverlayOperations` builds a real comparison trail precisely when the represented span and claimed rational difference check. It composes and reverses witnesses. Equal widths and readouts alone do not suffice, as shown by the shifted-span counterexample.
- `SpikeCutoffOptimalPlan` and `SpikeCutoffSynthesis` compute the least sufficient worst-case query height and construct a valid adaptive tree from bounded nonempty receipts. It correctly reconstructs each compatible candidate and no valid deterministic threshold tree has lower worst-case height. This is a logical query bound, not a runtime bound.

Source SHA-256, in file order above: `8de25f21ce1a0fc455c9f5c15831b0591897a9369760677522d5251e896a8b7a`, `ffdd870540316ca10137b4a9c12f277ba8d7f31a0287c51f57c27111b2c29369`, `50539b4a47b0a3a7b781af12a116ae6c3aa38cab71aeb4c5268b6d95b51e3244`, `e8b3a92ae53c6ca57a7198ad796a5d74e12e358ecb20a69e256a5aab65120d83`, `ee77cc2e3bd137ab3948cff12b1095ffa3f85fb1d3bc0b52dc6ae90a82bc4daa`.
