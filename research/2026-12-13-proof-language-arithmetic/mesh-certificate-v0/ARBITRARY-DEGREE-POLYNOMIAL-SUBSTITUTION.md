# Arbitrary-degree polynomial and controlled-secant substitution

Lean verifies `PolynomialQuotientSubstitution0325.increasing` and `.decreasing` for exact rational Horner polynomials of any finite degree, on a signed quantitative separating chart. The actual Jacobian-weighted mixed rational mesh family is supplied and Cauchy and agrees with the order-free regularized quotient integral between completed image endpoints. The source endpoints are strictly separated and the target quotient chart is guarded; image order, approximation and cut receipts are derived.

- `increasingFromDerivative` and `decreasingFromDerivative` use a single positive lower or negative upper bound on the polynomial derivative over the source chart. `PolynomialDerivativeGuard0325` transfers that bound exactly to all secants via exact polynomial mesh sums, without assuming the mean value theorem. The coefficient test in `PolynomialPositiveSecant0325` is one possible way to supply a margin.
- `cubic` works for the map x cubed even across zero, where its derivative is zero. It derives a cubic separation estimate in place of a positive derivative lower bound. `cubicStationary` independently checks the zero derivative there.
- `HornerMeshMeter0325` computes the source mesh cutoff from the coefficients, ordinate/chart bounds and target precision. The estimate does not depend on the number of cells, and accepts off-cell tags and zero-width leaves. `CompletedPolynomialCoordinate0325` identifies the coordinate name with independently read completed Horner arithmetic.
- The separate `ControlledSecantSubstitution0325` theorem does not assume a polynomial map: it takes a uniformly controlled exact two-point secant, uses its diagonal as the Jacobian readout, and takes a signed separation modulus. This is not a claim for arbitrary nonmonotone maps, nor a certificate that any supplied polynomial is monotone.

Lean 4.19.0 independently replayed the sources below, exit 0. The completed substitution results use only `propext` and `Quot.sound`; no choice or `sorryAx`.

```
5c5a72add2aecca4f5e4c4f31b4d718b541cd71829f4a6213afb76e36c09bc0c  ControlledBranchSubstitution0325.lean
1ff8f55ec62966d00cba68dedc18472db03e655391a9054ea657f5666154eb77  CompletedPolynomialCoordinate0325.lean
2fa66ee37f01f202bbb100e84711cb3fcc8b854a9df3ade9d7b0756796521ed5  PolynomialSecantRate0325.lean
21e9a92a9ff8d1a285252576e3c644fede85a37f28934628c03c39a50f2fd6c7  PolynomialPositiveSecant0325.lean
2122ab30c0012b805bbdf3170edc433a362f120d46eb37e6c4b72683d97dd165  PolynomialDerivativeGuard0325.lean
02399ccdad74f6a8af7b99a04a4bfaffc0baaae44f65f8febcfc39279365b758  CubicStationaryRate0325.lean
4e948a62ae06dfd78003956c748dbbf32a9255909302db0f5469c6ccd4bdc1c4  HornerNonlinearPush0325.lean
2deb6f284166bc65013136dd607a16f18af1b7cd711d6f7db56e2dc728a7f17f  HornerSecantMeter0325.lean
4dbadb5eb7d6b7c2b22f579553dbdf559b5ea3fe2951eef50deb3a58ba342ace  HornerMeshMeter0325.lean
c04ac3e376fa6ec8e9066446fe247590bb1cee680e910b9b48c4b575d3cf0e45  ControlledSecantMesh0325.lean
0031875f5d8336c4414a7803ad370438332e47b7f9ea21580ad99323aa09f0ae  ControlledSecantSubstitution0325.lean
c6e9f4cb16b2b2b0a30b6868a7fd0d792baf8cdb3e83a58f217a6a9c8689092e  PolynomialQuotientSubstitution0325.lean
```
