# Adaptive quadratic denominator checks feed ordinary FTC

All files independently replayed with Lean 4.19.0, exit 0.

- For any integer quadratic coefficient row with positive common stock on [0,1], the raw lift computes doubled Bernstein controls without requiring parity. An exact complementary-coordinate identity transports any accepted lower bound to the original Horner denominator. Given a positive margin and the checked reciprocal scale inequality, ordinaryRecursive derives the existing ordinary quotient FTC conclusion for any polynomial numerator. It uses the exact bound directly, without constructing the old uniform denominator mesh.
- Recursive control checking tries the current bound before subdividing; acceptance is sound for all represented coordinates and persists at greater bounded depth. Failure is inconclusive. The centered near miss (x−1/2)²+2⁻²⁰ passes one split. The off-center version (x−1/4)²+2⁻²⁰ returns false at depth 1 and true at depth 2 in the raw doubled controls, and its quotient FTC theorem checks. The centered fixture separately has an exact completed-square global lower bound of 2⁻²⁰ in the raw evaluator.
- Independent exact-zero path: the integer-only numerator tester now probes endpoints and bounded dyadic midpoints before computing a multiplicity basis. The padded doubled-root fixture with negative common denominator misses at depth 1, then returns 1/4 at depth 2. A miss still delegates to the earlier complete checker.

The stated results use propext and/or Quot.sound, with no reported Classical.choice or sorryAx. This is not an arbitrary-degree adaptive checker, universal finite-depth success, or a full real FTC. Positive and exact-root checks remain separate interfaces.

- `BernsteinMidpoint2005.lean` SHA-256 `f01a0d3fbce8e9cdcc8de6b093f974fad2301fcb9bc088319092e755e5013312`
- `BernsteinRecursive2010.lean` SHA-256 `b77016034cf6b703854371c13ae1a437fbc502d9d4f2d6c5e232cb76a957858b`
- `BernsteinRawQuadratic2010.lean` SHA-256 `8bda6d76c5e15e93bb8fdb2d5c8b384b07c5a0c3d70cf9c44fd24a9e5301a320`
- `RawDyadicProbe2010.lean` SHA-256 `4aba70eb205cdc862481089d72f1abb1a9dbd1d9dc4e85fc0f748a2c010da442`
- `NearMissSquare2010.lean` SHA-256 `33be1961c7abd0e0df8c8152621b032bbac74c98cf63cf75197fa1867aa67e13`
