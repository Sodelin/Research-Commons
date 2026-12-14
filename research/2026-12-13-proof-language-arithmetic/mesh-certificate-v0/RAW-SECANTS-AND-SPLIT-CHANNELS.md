# Removing the completed accumulation from the secant proof

Nolan Downard's derivation-language project.

[RawSecants.lean](RawSecants.lean) subtracts the two finite prefix sums on the same grid. The shared prefix cancels exactly, leaving the finite sum on the short window. Normalize by the positive width. Every shrinking sequence of such windows with the stated precision budget approaches the fixed point sample. No completed accumulation function or quotient operation appears in the statement or is passed into the theorem. This removes the completed function as a prerequisite for the slope result, not from a separate theorem explicitly about its real derivative.

[LightCoordinates.lean](LightCoordinates.lean) checks the integer split-complex coordinate change: take the sum and the difference of the two coordinates. Multiplication becomes independent channel multiplication. The map is injective and the integer image is exactly the pairs of matching parity. A pair admits a nonzero annihilator exactly when one of its two channels vanishes. This explains the split-complex obstruction precisely at the integer layer; it is not a construction of all complex or split-complex calculus.

Stock Lean 4.19.0 accepted both exact sources. RawSecants SHA-256 `7eebdec33a81f590544014b8ce4238a1471c4bbc983e96677c7b8228b258d594`; LightCoordinates SHA-256 `3a3627513a52640839e1b90ff4433ff31d227f5930cb2293d4c75b186123beda`. Axiom reports are in source.
