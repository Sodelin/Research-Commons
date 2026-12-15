# Canonical secants and a piecewise quadratic test

December 15, 2026, 06:40 UTC. Eight Lean 4.19.0 modules; 30 clean axiom probes.

- [CanonicalSecant](CanonicalSecant.lean) reconstructs off-diagonal secants from endpoint values using the existing sign-normalized exact ratio. At coincident representatives it uses the diagonal reading. Every valid packet agrees with this canonical reconstruction on its window, without assuming an additional representation law for coincident pairs. There is no need to supply an independent two-endpoint secant operation, but a joint modulus (or equivalent evidence) is still required. A pair of common one-coordinate moduli also suffices.
- [SecantPatchModulus](SecantPatchModulus.lean) reduces the joint modulus to diagonal continuity, a calibrated near-diagonal comparison to the diagonal reading, and uniform behavior on separated pairs. [SecantApartGuard](SecantApartGuard.lean) constructs the signed inverse guard from separation and proves explicit stability under perturbation of both endpoints.
- [TruncatedSquare](TruncatedSquare.lean) checks the exact divided difference of the square of the positive part, including the zero seam and the coincident endpoint. [TruncatedSquareCanonical](TruncatedSquareCanonical.lean) identifies it with the general reconstruction. The joint modulus for this example is not yet checked, so it is not yet an unconditional FTC instance.
- [SpikeCropRiskExec](SpikeCropRiskExec.lean) computes the minimax choice for exact rational crop endpoints by one comparison with the doubled threshold. [SpikeCropRiskCosts](SpikeCropRiskCosts.lean) computes both exact risks; mere outer enclosures give conservative guarantees, not necessarily the same minimax decision for the actual inner set.
- [PowerChoiceDelta](PowerChoiceDelta.lean) transmits no bit for a forced branch and one bit per contested branch, with canonical skip on ties and exact reconstructed masks. The abstract count theorem excludes any claim that every independent arrival necessarily has only forced branches.

[Independent Lean replay](canonical-secants-and-piecewise-test.log).
