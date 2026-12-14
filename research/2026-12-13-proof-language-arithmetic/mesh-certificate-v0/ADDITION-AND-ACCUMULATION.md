# Addition of real names and the forward calculus band

## Real-name side

[RealAdd.lean](RealAdd.lean) gives exact rational addition without reducing either denominator. For a target reciprocal precision, request twice that precision from both operands. The whole error is bounded by the sum of the two half-errors. Lean checks that the resulting stream is Cauchy, that replacing both inputs by equivalent streams leaves an equivalent sum, and that addition therefore defines an operation on the actual Cauchy quotient. It does not decide equality, require a field of real scalars, or yet supply multiplication, order or completeness.

## Calculus side

[AccumulationBand.lean](AccumulationBand.lean) checks the forward implication's finite estimate. If a sampled height stays within the allowed band of a reference height on the whole short interval, then any tagged mesh sum differs from the flat rectangle by at most the interval length scaled by that allowance. The check also covers reversed orientation. It does not assume the tags agree, or that an integral primitive already exists.

For the hand passage to the derivative, take an accumulation name that has the proved short-interval integral and a supplied local continuity rule at the point. A small enough interval then has the height band just checked. Passing the bound to the integral name and dividing by the interval length gives the derivative error bound, namely the original height allowance. The remaining formal joint step is to prove additivity and restriction of the rational integral names and identify this finite band with the corresponding real-valued difference quotient. The stronger converse from pointwise derivatives also needs finite gauge coverage, as recorded in [the previous split](REAL-AND-FTC.md).

## Exact verification

Stock Lean 4.19.0, existing package plus these two files, both exited zero. RealAdd source SHA-256 380842ab0fca2664a1250a7af53465fef663bd56ddd5eadde3eed8d685990444, execution chunk 378205 / final poll 1b2177. AccumulationBand source SHA-256 82bd3d5792581d6fb062e6b0397545ca02c8b561a353223b4ea29b03718c0650, chunk 5f3955. Printed new statements use propext, Classical.choice and Quot.sound through the present proof terms; no sorryAx. No claim that the full ordered field or general FTC is checked.
