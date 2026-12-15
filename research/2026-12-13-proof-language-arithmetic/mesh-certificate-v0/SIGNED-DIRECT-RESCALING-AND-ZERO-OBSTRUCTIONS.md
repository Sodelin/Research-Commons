# Signed direct rescaling and zero obstructions

The direct runner derives the least positive common integer scale at a fixed subdivision depth for either sign, producing ordinary quotient FTC for the original raw expression. It returns an exact point outcome when the endpoints coincide. On a positive-width interval, it succeeds exactly when the minimum depth-leaf control is strictly positive for one orientation; the two orientations are mutually exclusive. A miss means the requested depth did not certify either sign, not that the denominator vanishes.

- [Reflection](BernsteinReflection2125.lean) preserves compact degree and automatic upper cap and negates compiled controls, including negative stored denominator.
- [Exclusion](BernsteinSignExclusion2125.lean) proves that the sign tests cannot both succeed.
- [Negative scale and original FTC](BernsteinNegativeScale2125.lean) supplies the exact threshold, least gain, no-gain condition, and actual original quotient proof.
- [Direct runner](DirectSignedRunner2125.lean) checks both signs automatically and certifies the original expression. On the mirrored quadratic fixtures the minimum is 3 at depth 2 for either sign; the earlier depth rejects.
- [Structural audit](SignedDirectAudit2125.lean) connects a positive leaf control minimum to strict positivity throughout the parameter window. The sign-changing linear row and a quadratic that touches zero are rejected at **every** depth. No general finite-depth existence for arbitrary strictly sign-definite rows is asserted.

All five modules independently replayed in Lean 4.19 with exit 0. Main declarations depend only on `propext` and `Quot.sound`, not `Classical.choice` or `sorryAx`. The next obligation is an eventual-depth theorem under an explicit quantitative uniform margin; until then a depth cap remains an input.
