# Exact Bernstein denominator guards

This is a companion to [Guarded quotient calculus](GUARDED-QUOTIENT-CALCULUS.md). The guard proves nonvanishing on **every rational point in a cell**, not only at chosen samples. It is standard Bernstein theory with a small integer replay, not a new range theorem.

## Checked certificate

For nonnegative integer barycentric weights x and y with positive sum d, let the normalized cell coordinate be x/d. Represent the polynomial on that cell in the ordinary power basis, clearing all positive coefficient denominators first. The Lean function `homo` evaluates its homogeneous numerator over d to the degree of the polynomial. The integer control generator `toControls` uses one recursive Horner step: a constant row for the leading-at-zero term plus the previous control row shifted and multiplied by its new index. The scale is the product of positive degree steps. This avoids binomial coefficients and division in the generator. `controls_conversion` proves the generated control row equals the original homogeneous polynomial after clearing this extra scale, for **every degree**. `converted_gap` derives lower and upper cell bounds from bounds on all generated controls, without assuming a sampling or calculus theorem.

The example denominator x²−2x+2 on [0,1] generates integer controls [4,2,2] at scale two. Thus one cell certifies a lower bound of one. Under the earlier midpoint test with the global first-difference bound four, that same cell does not pass: its midpoint value is five quarters and its interval allowance is two. This is a concrete case where a split is avoidable, not a claim of universal dominance.

## Checked exact midpoint reuse

`midpoint_left` and `midpoint_right` prove that the two child control rows are the exact restrictions of the same polynomial for every degree. The child generators use edge values of the de Casteljau triangle, after absorbing the powers of two into one common scale. Internally the left child changes homogeneous coordinates from (x,y) to (x,x+2y), and the right child to (2x+y,y); both double the denominator coordinate sum. This supports reusing the certified parent controls on subdivision without importing claims from finite tests. It is a proof model, not yet a fast mutable triangular implementation.

## Limits and verification

A failed sign guard is inconclusive. It does not prove a root or certify that an arbitrary rational function is defined; any cancellation of removable holes must be a declared extension of its domain. The termination argument for a supplied true denominator gap, exact Sturm fallback for root decisions, and incorporation in the higher-level quotient checker remain separate from these kernel theorems.

Native stock Lean 4.19.0 (6caaee842e94), exit zero, receipt 09cf0e. Source SHA-256: `7f06de8b4c3700826c522fc48ff8d18b1ff85665ee660e1264fd35a8de53c3aa`. Conversion, bound and both subdivision theorems print [propext, Quot.sound], without Classical.choice or sorry. The concrete generated control row has no printed axioms.
