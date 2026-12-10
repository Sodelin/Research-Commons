# Exact winding-four length for adjacent five-offset menus, a=11,...,16

Let the allowed offsets be {0,1,a,a+1,a+2}. For m=4 and signed profile (4a,−4(a+1),0,4,0) in that order, the minimum number of rows is

    N_a(4)=4(a+1)+5=4a+9,  for a=11,12,13,14,15,16.

This is a bounded exact computation using a hand restriction, not a general formula at m=4 or a claim about other windings.

## Lower bound and a constant local crossing register

The paired-crossing inequality already gives N_a(4)≥4(a+1)+4. The strengthened even saturation proof ([the final even-saturation proof](even-saturation.md)) further proves that equality would have exactly one ++ crossing, one −− crossing, one down crossing, no up crossings, and precisely two unmatched exceptional edges, one negative a and one positive T=a+2. It also forces exactly two canceled pairs at each a and T and no others, so the full two sign histograms are prescribed.

In the established annular drawing, a selected T edge from physical row r crosses precisely the a edge from physical row r+1, if the latter is also selected. Thus during increasing-row sweep the signed T in the previous integer row and the signed a in the current row determine whether they make one of the required crossings or are unmatched. This holds also across skipped rows, treating their signs as missing. The final row's T edge, if any, has no successor row and must be unmatched. A five-bit register allows exactly one occurrence of each required crossing/unmatched kind and rejects all other kinds.

The usual finite sweep stores each frontier column's used sign role and pairs the live endpoint slots of all already scanned paths. Each next row (or skip) is legal precisely when it neither duplicates a sign role nor finishes a component before the sole final closure. The replay visits only states reached with the fixed histograms and register, rather than generating the full sweep graph. The memo key includes frontier, all remaining signed counts, previous T sign and all crossing bits. It is safe to reject a state if an open column slot is below the smallest still-available offset of its missing role (future rows only increase), or if there are more than two live slots per remaining selected row (each can fill at most its two old roles). Leading skips are unnecessary because of translation; every nonempty unfinished component has live endpoints. These are the only mathematical prunings besides the five-bit register and exact repeated-state closure.

None of the six choices reaches terminal with all counts and crossing bits as required. Respectively the bounded native visits are 226,930; 362,047; 559,858; 842,316; 1,236,792; 1,776,894, with no cap reached.

## Upper witness

Take the earlier general winding-three word for b=1 ([the earlier winding-three witness](https://github.com/Sodelin/Research-Commons/blob/3a232cf4c52e8d824a2ffc9f2b2a800249210d9d/research/2026-12-10-proofbridge-generic-moment-thresholds-and-five-offset-cycles/five-offset-winding-three.md)) and sort its rows in physical increasing order. The initial cyclic row run is 0,−a,−a−1,...,−2a+1; the minimum −2a+1 has the row pair (D,1), and the second minimum −2a+2 has pair (0,1). All remaining cyclic runs lie strictly above the second minimum: the endpoint totals after that low point are −a+1,2,a+2,5,a+4,a+3,2a+3,a+6,4,4−a,2−a,1,0 in traversal order. Because each intervening pure run is monotone, those endpoint comparisons suffice. Thus these two initial sorted rows give the common frontier with open column path a−1→0 relative to the next row.

Insert the unit return W from the adaptive five-offset construction at that frontier. It supplies signed gain (a,−D,0,1,0) at cost a+3=D+2 and restores the same frontier. Starting from the length 3D+3 winding-three witness gives a winding-four cycle with 4D+5 rows. This upper construction actually works for every a≥5; the exact lower test here was made only on a=11,...,16. The companion replay reconstructs and physically checks the connected row/column witness and its full signed counts for every stated a.

Run A=11 node a11-a16-winding-four-verify.js, through A=16, with Node.js. No solver, installation or external input is required. This is integer replay plus a hand obstruction, not a full Lean proof.
