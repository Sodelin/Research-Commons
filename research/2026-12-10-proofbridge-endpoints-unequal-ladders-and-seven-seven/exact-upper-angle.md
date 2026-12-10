# Exact upper endpoint as a unique algebraic stationary configuration

The global upper endpoint \(H_*\) of the additional angle obstruction is attained at a **unique sorted nonreflective shape and quartet**: deletion 1 in the five-root quintic order, at the unique stationary point \(\tau_* \in (0.00736170,0.00736173)\). The precisely certified endpoint interval is
\[
 2.63932159726 < H_* < 2.63932159728.
\]
This is an exact polynomial-system isolation of an algebraic endpoint, not an expanded univariate minimal polynomial. With the already explicit radical lower endpoint \(L_*\), it makes the complete angular classification usable without an optimization over unspecified competing branches.

## Global branch exclusion and unique maximum

Use the exact one-dimensional chart \(\tau=a-b\), \(\sigma=a+b\), \(D(\sigma,\tau)=0\) of the lower endpoint proof. Its certified root bracket in \(\sigma\) is unique and monotone for the entire sorted arc. The exact upper proof applies to all \(\tau\in[0,11/50]\), which includes the sorted strict arc. For each interval it encloses the five real projected quintic roots and compares all the relevant ratios using the alternating rectangle corners.

Denote the five larger cyclic ratios by \(R_j(\tau)\), \(j=0,\ldots,4\). The independently replayed contiguous cover verifies:
- \(R_j(\tau)<2.63932\) for every \(j\ne1\) on the whole curve.
- \(R_1(\tau)<2.63932\) outside \([0.002,0.015]\).
- \((\log R_1)''(\tau)<0\) inside \([0.002,0.015]\).

The third fact is proved with exact implicit derivatives of \(\sigma(\tau)\) and each of the four retained quintic angular roots, just as for the lower endpoint but using the ordinary cyclic ratio
\[
 R_1=\frac{(z_3-z_1)(z_4-z_2)}{(z_3-z_2)(z_4-z_1)}
\]
on the retained ordered roots \(z_1<z_2<z_3<z_4\). The verified ratio is greater than 2 on that concavity box, so this is indeed the larger convention. Both the polynomial coefficients and the interval sign checks use exact rational arithmetic. The global cover splits whenever any inequality cannot be certified.

The exact stationary-bracket replay separately proves that \((\log R_1)'>0\) at \(\tau=0.00736170\) and \(<0\) at \(\tau=0.00736173\). Thus strict log concavity gives one stationary point in the bracket and the unique maximum throughout its concavity interval. A value inside the bracket already exceeds \(2.63932\) by exact evaluation, so all other branches and all shapes outside the concavity interval are excluded from the global maximum. The stationary-bracket calculation then uses the concave tangent bound at its rational midpoint and exact rational exponent comparison to give the displayed \(H_*\) enclosure.

## Exact algebraic isolation (without expanding an eliminant)

The stationarity system consists of the following equations and inequalities over rational data:
1. \(\tau\) lies in the rational bracket \((736170/10^8,736173/10^8)\), \(\sigma\) lies in its unique root bracket of \(D(\sigma,\tau)=0\).
2. The five real angular roots, in increasing order, solve the signed-cofactor quintic \(F(\sigma,\tau,z)=0\) from the four-ray classification proof. Delete its second root, the \(j=1\) branch.
3. On the four remaining ordered roots use the exact rational function
\[
 z_i'=\frac{F_\sigma(\sigma,\tau,z_i)D_\tau(\sigma,\tau)
                -F_\tau(\sigma,\tau,z_i)D_\sigma(\sigma,\tau)}
               {F_z(\sigma,\tau,z_i)D_\sigma(\sigma,\tau)}.
\]
Set the derivative of the logarithm of the displayed cyclic ratio to zero. This is a polynomial equation after multiplying by its nonzero derivative and ordered-difference denominators.
4. Set \(H_*\) equal to the displayed cyclic ratio of the retained angular roots.

The root-order inequalities, stationary signs, and strict log concavity select a single solution in this region. In particular \(H_*\) is precisely specified algebraically, even without expanding a potentially unwieldy one-variable resultant. The lower endpoint remains the separately proved exact radical.

## Exact coverage and replay

The accompanying [global replay](verify-exact-upper-angle.py) starts from the closed intervals [0,.002], [.002,.015], [.015,.22]. It applies the concavity criterion only inside the middle interval and the exterior cap on both outside intervals. The exact replay checked 4,563 subintervals, maximum dyadic depth 15. Both extrema of every subdivision are retained, so the three intervals form a contiguous cover including the boundaries.

An earlier program had an unchecked gap (.002,.003) and is not the global certificate. The corrected version makes the required partition literal; a separate exterior/central-band audit gave the same conclusion. The polynomial and interval method is by the stability lane; the contiguous-driver repair and exact independent replay are from the proof audit.

The [stationary-bracket replay](verify-angle-stationary-bracket.py) gives opposite exact derivative signs and the conditional midpoint/tangent inequality; the now-certified log concavity discharges that condition. The exact enclosing decimal presentation is 2.639321597267821–2.639321597271676. The sorted shape lies in σ∈(2.5612295308,2.5612295335), τ∈(.00736170,.00736173); this bracket is on the strict sorted arc and is nonreflective. No floating operations are used to accept any of these comparisons, and this is not a Lean kernel proof.
