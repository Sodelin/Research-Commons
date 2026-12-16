# Guarded rational substitution for completed quotient integrals

`RationalCoordinateSubstitution0330.increasing/decreasing` verifies actual mixed-mesh substitution for rational polynomial ratios on windows with a denominator guard and signed quantitative separation. Their derivative-based versions derive separation from a guarded signed lower or upper bound on the quotient-rule Jacobian. The `reciprocal` instance verifies substitution for x ↦ 1/x on a positive source interval directly from the sign of its lower endpoint; no separately supplied inverse, order certificate or derivative margin is required.

- `RationalCoordinate0330` gives the exact algebraic two-point rational secant and cofinal control. The on-chart formula divides only by the product of guarded denominators, never by the distance of the two samples. `RationalCoordinateDerivativeGuard0330` transfers a signed derivative bound to all secants through exact mesh comparisons. `ChartLocalSecant0330` separately generalizes the substitution interface: exactness only on the source chart suffices, because the certificate can be defined outside it without affecting on-chart controls or the Jacobian readout.
- `CompletedRationalCoordinate0330` proves the guarded denominator of the independent completed Horner evaluator is apart from zero and has a fixed signed bound. The completed coordinate equals division of independent Horner reads. `CompletedRationalClearing0330` proves exact clearing and uniqueness; `RationalIntegralCoordinateRecode0330` shows those independent representations yield the same integral as direct coordinate readouts.
- `ReciprocalOrder0330` verifies an explicit separation rate, and `ReciprocalMesh0330` checks the signed push for arbitrary mixed rational meshes. `ReciprocalIntegralRoundTrip0330` verifies that twice taking the reciprocal recovers center and endpoint names and the original integral. The two reciprocal Jacobian factors have exact product one.

The target integrand is still a guarded local regularized quotient; the completed source span is strictly separated. The general rational map must be guarded and supplied with a signed separation certificate or signed derivative bound. This does not include poles, arbitrary orientation changes, or all rational maps by default.

Lean 4.19.0 independently replayed the sources below with exit 0. The completed substitution statements report only `propext` and `Quot.sound`, without choice or `sorryAx`.

```
235f2c6fd3188978eed345c4805e65bfd40220b29ac7b10a4ab452ceec925027  ChartLocalSecant0330.lean
808d9343a08e115275cf483ac98cb24695900083860960f68fc87480e3b0ff1f  RationalCoordinate0330.lean
1010e568a485a2104a3593a084d12c1fbe676180b84ff1575b6ae4f3b4566bb3  RationalCoordinateDerivativeGuard0330.lean
0fa9b5c7160dabd7c0f99a864d3451a70cea8cc7e631ea7f2abdaf90e3782913  ReciprocalOrder0330.lean
cd75ad69b8ec05081bfc24de0727f933c301fb833799727291edc1140e1bb00c  CompletedReciprocalChart0330.lean
5169211dcb3e3fee28b98ae4992cb1636a5623045230a51e123508c6e6d1bf87  ReciprocalMesh0330.lean
2b366cf6f4edbe81b2ed3db479d62f8077de5dd5ef55b661f93ace5c3a836e1d  CompletedRationalCoordinate0330.lean
f39022ded72aedfcdf03264a0def6db8428ec75cefe6dafcc551bbdbe0ebde34  CompletedRationalClearing0330.lean
6ae4efb3f71d94492dceb20995c8fe67d559e9be4c3c633b8afe0f802d6f67bd  RationalCoordinateSubstitution0330.lean
98b2153342c96c9fbd7ee00258ff671fbd190a6f4950ed6c314a01141aca5e66  RationalIntegralCoordinateRecode0330.lean
d1a9768c0908cc4080fff797fda6d12c65facf5a64cfce49285ca9a8a030d47c  ReciprocalIntegralRoundTrip0330.lean
```
