# Sharper universal five-offset ray construction by longer U–V–Z pump

For every integer a≥7, let S={0,1,a,a+1,a+2}. Let N_a(m) be the least row count of a simple connected alternating cycle with signed profile (am,−(a+1)m,0,m,0), m≥1. Put

    h=floor((a−3)/2), e=a−2h−3 ∈{0,1},
    g=gcd(h−1,2(a−2)), x=(h−1)/g, y=2(a−2)/g, z=(a−1)x+y,
    P=4(a−2)h/g, C=x(a²−5)+y(h(a+3)+2)+za.

For m−1=kP+r, 0≤r<P, a uniform constructive upper bound is

    N_a(m) ≤ a+1+kC+r(a+3).

Its limiting upper slope is C/P=a+9/4+1/(4h)+(h−1)/(4h(a−2)). For a=7,8 this is the previous upper a+19/8+1/(8(a−2)); for every a≥9 it is strictly smaller. The a=9 slope cap, for example, is 159/14, achieved by inserting 42 winding units at cost 477. No optimum equality beyond separately established lower results is asserted by this construction. The correction above a+9/4 tends to zero as a grows.

## Source dependencies and strengthened loop

Use the same frontier and words as in [the companion constructive upper-bound proof](universal-upper.md). That hand proof shows that U and Z return to the common frontier with projections (1−a,3a−7,3−a) and (1,1,−1) and row costs a²−5 and a, respectively. It also shows the primitive base of cost a+1 and the unit pump W of cost a+3. The companion script here independently reconstructs those words. The new ingredient replaces V by V_h with more T-charge at the same frontier.

Abbreviate I=(0,1), J=(0,a), E=(a+2,1), F=(a,1), B=(a+1,1), and s for a skipped row. The frontier is the open directed column path a−1→0; an I run traces consecutive increasing column coordinates. Define V_h as:

* Prefix I^(a−3).
* For j=0,...,h−1, take J I^(2j) E F I^(a−4−2j−δ_j), where δ_j=e if j=h−1 and zero otherwise.
* Tail J s^e I^(a−3−e) B s.

These exponents are nonnegative: the shortest unit run in the repeated part is one. Prefix I^(a−3) leaves 2→0. The first block has width a−1 (h≥2) and gives the two paths a+3→2→0→a and a+2→3→…→a−1, so the next incoming arcs are 3→0 and 4→1.

For j≥1, the entering arcs are 2j+1→0 and 2j+2→1. The block has width a−1−δ_j. Its two full paths in local absolute coordinates are

    a+3+2j → 2j+2 → 1 → ... → 2j+1 → 0 → a,
    a+2+2j → 2j+3 → ... → a−1−δ_j.

Their interior vertices are distinct and below the width: the first uses 0 through 2j+2, the second starts its internal increasing run at 2j+3. Their live endpoints are distinct and at or above the width. Shifting leaves 2j+3+δ_j→0 and 2j+4+δ_j→1+δ_j. Consequently the tail's incoming arcs are a−2→0 and a−1→1+e. The tail is of width a and gives the sole path 2a−1→a−1→1+e→…→a−2→0→a, leaving the original frontier again. All paths account for every arc, so no intermediate closed component or colliding column role is possible.

The h copies of E give p_{a+2}=h; the h copies of F and h+1 copies of J give p_a=−1, and B gives p_{a+1}=1. The selected-row count is (h+2)a−h−4−2e=h(a+3)+2, using a=2h+3+e. This proves V_h for all a≥7, not merely bounded instances.

## Straight-ray combination

For U^x V_h^y Z^z, the A-coordinate cancels by z=(a−1)x+y, and the T-coordinate cancels by (h−1)y=2(a−2)x. The D-coordinate is exactly P. Profile balance and equal entering and exiting relative port displacement then force the full profile (aP,−(a+1)P,0,P,0); the row cost is C. Insert k copies of that return and r copies of W into the primitive base to obtain the displayed bound. For the slope comparison, C/P=a+9/4+1/(4(a−2))+(a−3)/(4h(a−2)), which decreases strictly with h at fixed a. The old V corresponds to h=2 and equality therefore holds exactly at a=7,8 in this comparison.

## Replay and limits

The package-free companion Node script checks the complete column walks, actual signed counts, and the arithmetic comparison across a=7,...,50, giving 220 open-walk checks and 308 complete cycles. The universal result rests on the given hand path arguments. It is only an upper construction, and the true minimum and slope may be smaller wherever no independent matching lower is available.
