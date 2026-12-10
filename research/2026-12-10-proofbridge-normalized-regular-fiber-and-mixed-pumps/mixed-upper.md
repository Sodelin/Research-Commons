# Closed-form finite optimization of mixed five-offset pumps

For integer a≥7 let S={0,1,a,a+1,a+2}, and let N_a(m) be the minimum row count of a simple connected alternating cycle with signed profile (am,−(a+1)m,0,m,0), m≥1. Put

    K=floor((a−3)/2), s=K−1, X=2(a−2), M=m−1, F=floor(M/2),
    x=floor(sF/[X(s+1)]), Y=min(Xx,F−Xx).

Then the following is a universal constructive upper, and is the **exact least row count within the explicitly specified pump library**:

    N_a(m) ≤ a+1+(a+3)M − (3a−7)x − Y.

The library here is the primitive winding-one seed, arbitrarily interlaced copies of the return words U,Z,V_h for every 2≤h≤K at its common frontier, and the winding-one return W. This is not a claim that no other alternating cycles are shorter. Unlike using only the fastest asymptotic pump, the mixed library can improve finite bounds before that pump first fits. For example a=12,m=55 gives 787 here, whereas the fastest-asymptotic pump of the older recipe gains 160 winding at once, so that recipe only gives the unit-pump bound 823 at m=55.

## Loop family and hand verification

Use the same column-path frontier H and seed as in [the original constructive proof](https://github.com/Sodelin/Research-Commons/blob/ba56cb5559a845de6fa87b0ead0bdfa35b621c46/research/2026-12-10-proofbridge-calibrated-polygons-and-a9/universal-upper.md). In that hand proof U,Z return to H with projected profiles (1−a,3a−7,3−a) and (1,1,−1) and row costs a²−5 and a. The base seed costs a+1 and its W return costs a+3 per added winding. The present companion script reconstructs these words and checks actual column walks.

In the adaptive construction ([longer-pump proof](https://github.com/Sodelin/Research-Commons/blob/ba56cb5559a845de6fa87b0ead0bdfa35b621c46/research/2026-12-10-proofbridge-calibrated-polygons-and-a9/adaptive-upper.md)) V_h was chosen at h=K. Exactly the same path argument in fact works for every 2≤h≤K, now with e=a−2h−3≥0 (not necessarily only 0 or 1). For clarity write I=(0,1), J=(0,a), E=(a+2,1), F0=(a,1), B=(a+1,1), and s0 for a skip. The literal V_h begins with I^(a−3), then runs h blocks

    J I^(2j) E F0 I^(a−4−2j−delta_j), j=0,...,h−1,

where delta_j is e at the last block and zero elsewhere, and finishes with J s0^e I^(a−3−e) B s0. The initial I run leaves the relative open path 2→0. The first block has width a−1 and gives a+3→2→0→a and a+2→3→…→a−1. For each subsequent block, the entering paths are 2j+1→0 and 2j+2→1, and they turn into

    a+3+2j → 2j+2 → 1 → ... → 2j+1 → 0 → a,
    a+2+2j → 2j+3 → ... → a−1−delta_j.

For the final block a−1−e=2h+2 and j=h−1, so its second unit run still has length one; every internal coordinate is below that block's width. The distinct relative outgoing endpoints before the tail are a−2→0 and a−1→1+e. The tail gives 2a−1→a−1→1+e→…→a−2→0→a, restoring H. Each displayed unit chain increases through integer columns, and listing all the disjoint paths accounts for every arc and rules out premature closure. The projection of V_h is (−1,1,h), and its selected-row cost is h(a+3)+2.

## Entire library optimization

Suppose use x copies of U, y_h copies of V_h, z copies of Z, and r copies of W. Put Y=sum_h y_h. W is already a straight-ray move. Cancelling the first and third projected coordinates of the other words is equivalent to

    z=(a−1)x+Y,   sum_h (h−1)y_h = Xx.

Each of the Y summands in the second equation can be any integer 1,...,s. Thus the projection equations have a nonnegative integer solution exactly when ceil(Xx/s)≤Y≤Xx (also valid for x=Y=0). This follows by starting with Y ones and distributing Xx−Y increments, at most s−1 per summand. The middle projected coordinate of the combined nonunit return yields winding gain P=2(Xx+Y). Since these words all return to the same frontier, their total signed profile sum and moment balance force the other two coordinates of the straight ray as well. Their cost is C=(4a²+a−17)x+(2a+5)Y. Set r=M−P to fill the desired winding.

At a fixed feasible x the row count is a+1+(a+3)M−(3a−7)x−Y, so choose the largest Y allowed by both inequalities, namely min(Xx,F−Xx). Feasibility in x is equivalent to ceil(Xx/s)≤F−Xx, hence X(s+1)x≤sF. As x increases by one, this maximal Y decreases by at most X (the two affine functions under the minimum have slopes +X and −X). Therefore the saving (3a−7)x+Y increases by at least (3a−7)−X=a−3>0 on the feasible integer interval. The maximum x and corresponding best Y are exactly those in the displayed formula. This proves the upper and the scoped library optimum.

The smallest positive winding gain from the nonunit library is P_min=2(X+ceil(X/s)), realized with x=1. The asymptotically fastest ratio uses only V_K and requires x divisible by s/gcd(s,X), giving P_opt=2X(s+1)/gcd(s,X). When s does not divide X, P_min<P_opt, and at m=1+P_min this mixed result saves exactly (3a−7)+ceil(X/s) over the fastest-only recipe that would still use only W. These are exact statements about the construction, independent of any lower bound for unrestricted cycles.

## Replay

The companion Node script verifies the formula against direct finite optimization of valid integer coefficients, checks every individual return V_h in its sweep, and physically checks the constructed full alternating cycles at selected windings. Native Node exited zero: 35,297 arithmetic checks, 506 open V_h walks, 308 complete signed cycles and 36 strict-first examples. No external packages or source files are needed. The universal result is the hand proof above; the replay is independent bounded validation and not a Lean verification.
