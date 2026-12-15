# Represented power integrals, exact power composition, and finite choices

## Analysis

`NestedCofinalChartIntegral` localizes the cofinal-chart theorem to a rational subwindow while reading the original global target through its represented endpoints. The source root-enclosure condition is equivalent to a check in target coordinates. `RepresentedPowerIntegral` combines that with the exact rational power integral: for any integer exponent (nge2), a local rational source interval in [0,1], and arbitrary represented target endpoints within its power image, the weighted source readout agrees exactly with the directed target integral. No endpoint order, extra source mesh, or independently supplied root enclosure is chosen. The inputs still include global target integrability and local density of legal rational power preimages.

`PowerPullComposition1720` verifies the power chain rule directly in the rational representation. Two successive power substitutions of positive integer exponents are exactly the single substitution with their product exponent, at every legal tag, on actual finite meshes, and in the intrinsic integral. The factor multiplying the ordinate is the actual derivative of the combined power, not an assumed formula. This graph identity alone does not guarantee enough legal tags.

## Arithmetic

`MasonFiniteChoices1720` generalizes the rectangular law to any finite list of finite families. The actual GCD of the family LCMs equals the actual LCM of all choice-vector GCDs, coefficient by coefficient, and the dual law interchanges the operations. The vectors are positional and executable. An empty outer list contributes one empty vector. An empty inner family annihilates the choices and gives the verified unit/zero values for the two laws. No nonempty, matching, or equal-length premise is used.

`IrrationalPowerIntegral` checks a concrete genuinely nonrational endpoint for every exponent (n\ge2): the represented positive (n)th root of (2/3) has no rational alias, and the exact intrinsic integral of (n t^{n-1}) from zero to this root is (2/3). The integral equality itself is axiom-free; the nonrationality proof uses `propext`.

The one-pass nonlinear composition theorem uses the *combined* legal preimage density directly. It therefore does not require an independently supplied intermediate integral, sampler, or roster.

`MasonChoiceCertificate1720` verifies the choices pick exactly one row per family in original order. Their list length is the product of family lengths, including repeated occurrences as separate positions. `MasonNonconstantSharp1720` establishes a second infinite sharp Mason family with all three inputs nonconstant: for (F=X^n), (n\ge1), the checker accepts ((F^2,-(F-1)^2,2F-1)). The input degrees are (2n,2n,n), and the exact sparse support degree is (2n+1). This achieves the strict margin of one without a constant summand; it is a result about polynomials, not the integer ABC conjecture.

Lean 4.19.0, commit `6caaee842e94`. Seven independently rebuilt sources, exit 0. Of 42 explicit probes, 27 have no listed axioms and 15 list only `propext`.
