# Additive inverses and exact short secants

This checkpoint in Nolan Downard's derivation-language project separates two Lean-checked steps.

- [RealNegation.lean](RealNegation.lean) negates the exact numerator of every rational approximation. Negation preserves the agreement test, so it descends to the quotient. Adding a name and its opposite gives the zero class, regardless of representation. This supplies negation and therefore subtraction using existing addition; it does not supply real order, multiplication or completeness.
- [RationalSlope.lean](RationalSlope.lean) proves that the exact tagged average is the tagged accumulation divided by the positive window width, expressed by integer cross multiplication. The point sample and this average agree to any requested precision when the Lipschitz rate times the window width fits the precision budget. The proof works for every valid tagging, and it also works at every stage of the existing subinterval construction against the fixed rational point sample. The sign of the slopes is not restricted. For the unit-interval interpretation take the window endpoints inside the unit interval; the sampler implementation clamps out-of-range coordinates.

The slope result is the exact relative-error estimate for the forward fundamental theorem on the rational grids. It does not yet interpret secants as operations on a complete ordered real field or prove the full theorem at arbitrary real points. For the converse under merely pointwise differentiability, the real-tag coverage step remains separate. A finite check of examples is not used in either statement.

Verification: stock Lean 4.19.0 accepted both exact sources locally. The included axiom reports expose the usual Lean dependencies. The checked claims above are not claims of axiom-free foundations or of release CI results.

- RealNegation SHA-256: `2304c3e1161dda3c01b89945c7ee6753398817c5d6e6a69f28ebe7ce1ec64617`
- RationalSlope SHA-256: `d6c4bfd1708ed5d6bea48bd131df424fa339427396136acaab23de6a6a855cd2`
