# One finite mesh gives a root or a reciprocal guard, given a checked basis

`FiniteSquarefreeDecision1935.window` proves the complete finite-scan alternative for every signed rational polynomial row with a supplied checked multiplicity basis, on any ordered rational window:

1. A reciprocal guard verifies for the original denominator; or
2. The original denominator has an exact rational zero in the window; or
3. The original denominator has a represented zero at a cut whose readouts remain inside that window.

Endpoint zeros are checked directly. For nonzero endpoints, `MarginScaleTransfer1935` and `SupportExpose1935` derive all required scales from the actual support, evaluated Bézout coefficients and Horner bounds. A failed magnitude check on the computed fine mesh forces a leaf sign bracket or an exact grid endpoint zero. A successful check proves a guard, and the actual stocked identities carry it back to the original denominator. `MasonGridRoot1935` handles both sign orientations, uses explicit bisection for genuine brackets, and transfers zero on the same supported cut without presuming a sign change of the original denominator. Both mesh tests share a single underlying mesh.

The regression in `MasonEvenGridFixture1935` and `MasonEvenGridRepresented1935` computes the multiplicity support for (x²−2)² and explicitly constructs a represented zero in [1,2] from the descending support bracket. The original square itself does not change sign.

All included modules independently compiled in Lean 4.19.0; the integrated window probes use only propext and Quot.sound. This is a proved finite-scan alternative after the checked algebraic input is supplied. It is not yet a packaged executable decision function, does not prove total basis production for all raw inputs, and makes no complexity or full-real-algebra claims.
