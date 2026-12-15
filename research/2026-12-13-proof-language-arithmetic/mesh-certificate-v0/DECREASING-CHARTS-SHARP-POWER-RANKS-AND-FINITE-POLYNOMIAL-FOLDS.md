# Decreasing charts, sharp power roots, and finite polynomial folds

## Analysis

`DecreasingCofinalChart1710` uses rational and represented reflection to reduce decreasing charts to the existing constructive cofinal chart. Both round trips and reversed strict order are checked for arbitrary represented points, with no choice of the interval's orientation. A negative power on [0,1] is one explicit class of decreasing charts. `ReflectedIntegral1710` verifies that reflection agrees with the actual negative affine pullback, including the ordinate sign. `DecreasingIntegral1710` then transfers the intrinsic integral from both roots of the target endpoints, without deciding their order. Local cell-error and legal mesh witnesses remain necessary inputs to this construction.

`UnitPowerModulus` checks every positive integer exponent n on [0,1]. At source rank j the exact uniform inverse rank is j^n, attained at the rational pair 0 and 1/j. This is a lower and upper bound on precision, not just a sample. `RepresentedUnitPower` constructs the corresponding roots at all closed represented targets and ties the sharp rational example to the actual represented inverse.

## Arithmetic

`MasonFiniteLattice1710` proves exact finite folds of the total integer GCD and LCM, using the existing literal quotient certificates against any external polynomial. The outputs are invariant coefficientwise under changing order, repeating a row, or changing its trailing-zero representation. The empty GCD is zero; the empty LCM is one. Zero is neutral for the GCD and absorbing for the LCM. `MasonFiniteLatticeMeasures1710` checks the exact fold of integer coefficient contents and shows that the GCD is nonzero iff some member is nonzero, while the LCM is nonzero iff every member is nonzero, with the expected empty conventions.

`MasonSparseDisjointSupport1710` recovers every cross-block stocked Bézout witness from the actual accepted Mason input reports. Each compact factor divides its own support product. Concatenating the three actual folded support inventories keeps pairwise coprimality; it does not assert that compact rows are irreducible.

`MasonSparseTripleProduct1710` verifies the actual compact compiler returns exactly the canonicalized concatenation of the three input reports for their literal product, with equal exponents coalesced and no overlap splitting. The computed signed scalar is the product of the original signed contents.

Lean 4.19.0, commit `6caaee842e94`. Nine independently rebuilt modules exited 0. Among 49 explicit probes, 25 have no listed axioms and 24 list only `propext`.
