# Six-lane generalization: exact quotient envelopes and what they buy

This pass is about reusing the deduction, not checking more isolated samples. Standalone `RatioHull.lean` is checked in Lean; the other directions below are hand arguments, kept separate from the build.

## 1. Kernel: one exact interval rule for every finite ratio hull

Encode each sample as an integer numerator, positive denominator, and nonnegative weight. If every ratio falls in a common band then the ratio formed by summing weighted numerators and denominators falls in the same band, provided some weight is positive. The proof uses only addition, order, and multiplication. The affine endpoint theorem is an equivalence: checks at the endpoints suffice for every rational barycentric point, and the endpoints themselves are allowed. The four-corner theorem applies this to the quotient slope residual with two independent intervals of input data, using the same denominator slope in the numerator and denominator.

The numerical constant from a prior example isn't part of this interface. No fixed mesh, degree, choice of widths, quadratic assumption, or imported derivative rule is needed for this comparison. Lean 4.19.0 (6caaee842e94), exit zero d7e76e, SHA-256 `8c808e772e1c3a7b3bf78a1f91c0d5065f41ce8b53202b519b12be77b4ed7ab7`. The printed theorems have [propext, Quot.sound], no Classical.choice or sorry.

## 2. Quotient: preserve correlated inputs (hand)

For a nonzero signed step h, let q₀=Q(t), q=Q′(t), f=F(t), d=D(t), v=(Q(t+h)−Q(t))/h, and w equal the numerator Taylor remainder divided by h. The exact quotient slope error has numerator `w+f q−(f+d h)v` and denominator `q₀+h v`. Thus an a priori numerator remainder interval and a denominator-slope interval can be checked at four paired corner values on any eligible piece of the slope interval of fixed denominator sign. Intersect with the local gap condition; if there are two signed pieces, check separately (negate numerator and denominator on the negative piece). Neither a global gap nor a quadratic modulus is required for a local slope estimate.

This four-corner bound is exact for the independent finite intervals once the two appearances of v are kept connected. Any admissible pair of finite slope and remainder data can be realized by suitable quadratic numerator and denominator models at these two points. Such a realization does not promise compatible data across all points of a fixed function. If a pole can be approached with no guard, the robust bound is unbounded unless the numerator remainder uncertainty is zero and the affine numerator vanishes at the pole.

## 3. Tagged grids: compose signed residuals, not prematurely absolute ones (hand)

Give each tag its own remainder bound. A cell uses two remainder entries, one for either endpoint. Subtract them and telescope over all the cells; no common quadratic constant is required. To compare grids, combine signed coefficients of repeated residuals first so common terms cancel. An independent-box bound is optimal for the supplied bounds after cancellation, not necessarily for a compatible derivative. A second route compares intersecting cells using overlaps and the slope difference between the two tags; it does not require either grid to refine the other.

Pointwise rational control does not guarantee a suitable fine grid exists. On rational [0,2] let F be zero where t²<2 and one where t²>2, with proposed derivative zero. At each rational tag the return is locally exact, but a finite rational partition cannot avoid the cut, and the tagged sums are zero while the endpoint increment is one. A supplied finite gauge cover or uniform modulus addresses the missing piece; do not silently infer it from each rational point.

## 4. Guard refinements: nonmidpoint splits and degree elevation (hand)

The symmetric multiaffine blossom gives exact restrictions to arbitrary rational subintervals and makes restriction path-independent. After degree alignment, guards can be merged on a common refinement. For Bernstein controls at storage degree d, the difference between a control and the value at its associated sample point is bounded by `sum_{k≥2} binom(k,2) |s_k| / d` for power coefficients s_k on the normalized cell: compare sampling marked slots with and without replacement and charge the probability of a repeated pair. Constants and linear terms have zero error. This gives a bound proportional to squared cell width divided by storage degree for a fixed polynomial and bounded physical interval. One may trade balanced refinement for degree elevation to certify a strictly positive gap.

A finite guard need not attain the true minimum. At an irrational interior zero of a nonzero nonnegative polynomial, all the Bernstein weights of the containing rational leaf are positive; nonnegative controls cannot sum to zero there unless the polynomial vanishes identically on that leaf. For example the infimum of (x²−2)²+1 on [1,2] equals one, but a finite rational-leaf coefficient guard at exactly one cannot certify it. Arbitrary split/elevation and termination claims here are hand proofs, not added Lean extensions.

## 5. Real Cauchy names: general effective modulus (hand)

Replace the quadratic bound with a receipt at every rational scale r: for any inputs separated by at most r, the remainder magnitude is distance times μ(r), with effective μ(r) tending to zero. No monotonicity of μ is necessary if each scale receipt covers the entire ball. Reversing the inputs gives slope variation at most 2μ(r); telescoping along arbitrarily fine rational subdivisions makes this the bound on all the secants in a ball of radius r about the reference point. More precisely the best secant bound equals the best derivative oscillation bound on a nondegenerate closed ball intersected with the domain. The estimates carry to Cauchy names using equal-class approximants clamped within the named ball, then dividing only for apart endpoints. The exact slope-oscillation and real-name transfer are not kernel checked here.

## 6. Reverse direction: signed interval payments (hand)

Replace a constant slope cap by a superadditive signed interval payment. On each finite rational split, a child inherits a high debt per unit length; approximate **densities**, not raw increments, before selecting a child on uneven splits. Charge a summable selection and seam allowance, and supply a shrinking-width modulus. At the chosen cut, outward bounds on the two increments use a shared center that cancels, with a matching local lower payment rate. Bounds at arbitrarily late points on that path suffice. This is a scope extension of the reverse argument, not the general Lean reverse FTC and not a payment proof for a signed prime ledger. In particular isolated unpaid atoms can create unbounded local density.

## Next connection

Feed two exact Bernstein denominator covers and numerator/denominator difference receipts into the checker that emits this four-corner certificate. The kernel now checks the generic final comparison and unchanged sign on each piece; the full compiler from polynomial input and the arbitrary-real theorem remain separate deliverables.
