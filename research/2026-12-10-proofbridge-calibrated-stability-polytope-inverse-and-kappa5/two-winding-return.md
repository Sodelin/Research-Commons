# A universal two-winding return of excess three

For every integer a≥5, use offsets {0,1,a,a+1,a+2}, and let N(a,m) be the minimum row count for signed profile (am,−(a+1)m,0,m,0), m≥1. There is an explicit same-frontier two-winding return of selected-row cost 2(a+1)+3. Accordingly

    N(a,m) ≤ (a+1)m + floor((3m−2)/2)   (a≥5, m≥1).

In particular the winding-five upper is 5(a+1)+6 for every a≥5. This is a construction, not a matching slope or general equality claim.

## Frontier words

Write D=a+1,T=a+2, and let a pair (A,B) at physical row x make the directed column arc x+A→x+B. Use I=(0,1), J=(0,a), E=(T,1), F=(a,1), L=(0,T), B=(D,1) and s for a skipped row. Let H denote the frontier with the sole old path from relative column a−1 to 0, all other used columns behind the frontier. The primitive winding-one word B I^a has cost D and reaches H after its first two rows. The established unit word W, of cost D+2 and gain one, and the return Z, of cost a and projection (p_a,p_D,p_T)=(1,1,−1), are given in [the earlier constructive upper bound](https://github.com/Sodelin/Research-Commons/blob/ba56cb5559a845de6fa87b0ead0bdfa35b621c46/research/2026-12-10-proofbridge-calibrated-polygons-and-a9/universal-upper.md). For reference

    W=I^(a−3) J B s^(a−2) L F s^(a−2) E s I,
    Z=I^(a−3) L F s^(a−2) B s.

The new ingredient is the one-block version of the V family, which need not have at least two blocks:

    V_1=I^(a−3) J E F I J s^(a−5) I I B s.

The first I-run of V_1 shifts H to the relative path 2→0. In the following width-four block J E F I, the full column paths including that incoming arc are

    a+3 → 2 → 0 → a,      a+2 → 3 → 4.

After shifting four, the old paths are a−1→a−4 and a−2→0. The final width-a block J s^(a−5) I I B s gives the sole path

    2a−1 → a−1 → a−4 → a−3 → a−2 → 0 → a.

The internal coordinates occur before the new frontier and are distinct for a≥5. The endpoints become a−1→0 after shifting, exactly H. Thus V_1 returns to H, costs a+5 rows and contributes projection (−1,1,1): simply count J twice, E,F once each and B once. Joining it to Z gives projection (0,2,0), and because the returning port displacement is unchanged, full signed gain follows from signed count and moment balance: (2a,−2D,0,2,0). Its cost is 2D+3.

Insert j copies of V_1 Z and optionally one W into the primitive start. For m−1=2j+e, e∈{0,1}, the length is D+j(2D+3)+e(D+2), exactly the displayed upper.

## Verification boundary

The companion native Node script reconstructs all words and verifies all sign-role incidences, connected open returns, and full signed profiles and row costs. It checks 224 open returns, and 616 complete cycles for a=5,...,60 and m=1,...,11; native exit zero. The general claim rests on the path calculation above, not extrapolation. No Lean verification is claimed.
