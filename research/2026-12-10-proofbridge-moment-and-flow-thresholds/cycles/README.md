# A second exact cone for five consecutive offsets

Nolan Downard and Dot, December 10, 2026. Use the alternating simple bipartite cycle convention and sweep of the [original five-offset packet](https://github.com/Sodelin/Research-Commons/blob/72111761/research/2026-12-10-proofbridge-exact-fractional-ray/README.md), with displacement z=(p0,p3,p4) and minimum selected rows N(z). This extends the [two translated cones for the earlier potential](https://github.com/Sodelin/Research-Commons/blob/f91f6c3d/research/2026-12-10-proofbridge-two-view-bounds/cycles/README.md).

There is a second global lower bound

    L2(z) = -3p0 + p3 + 2p4 - 3 <= N(z).

Its equality set is exactly U+aA+bB+dD, for integers a,b,d>=0, where

    U=(-3,0,-1), A=(-2,0,-1), B=(-1,0,0), D=(-1,1,-1).

On that whole cone, N=4+4a+3b+2d. The edge length is 2N. Since A,B,D are a unimodular basis, membership for z=U+(x,y,w) is simply d=y>=0, a=-w-y>=0 and b=2w+y-x>=0. There is no residue exception on this cone.

## Proof

On each transition with selected-row count n and displacement (d0,d3,d4), put slack equal to

    2n + 6d0 - 2d3 - 4d4 + h(u) - h(v).

The integer heights in verify.js satisfy h(0)=0, h(49)=-6 and make the slack nonnegative on all 217 transitions. Summing along an accepted path gives 2(N-L2(z))>=0. A path with equality therefore uses only zero-slack transitions.

After dropping initial skip loops, successively remove a directed simple circuit whenever the remaining walk repeats a state. Exact zero-slack graph enumeration leaves the unique simple initial-terminal path 14 10 10 10, of displacement U. Each of the 14 possible simple internal zero-slack circuits adds a nonnegative integer combination of A,B,D. This proves the asserted necessary equality condition; skip loops at state 0 add nothing.

For sufficiency, the base path visits state 2 after 14 10, then state 1, then the terminal. At state 2 use b copies of 40 12 14 s (cost 3, displacement B) and d copies of 30 14 s (cost 2, displacement D). At state 1 use a copies of 20 04 10 10 (cost 4, displacement A). All these returns use only tight edges. The resulting accepted walk gives one literal simple cycle under the sweep correspondence, so the bound is attained.

## What this adds to the earlier cones

Write C=(-1,-2,1) and U0=U, U1=(-2,-1,0) as before. Since 2D=A+B-C and U0+D=U1+A+B-C, the new cone contains both-parity sectors Ut+aA+bB-kC, for k>=1 and a,b>=k. In those sectors it supplies the exact extra row count k-t over the earlier rounded bound. This is a positive-p3 sector that the earlier c>=0 formulas did not classify. The equality result concerns this particular global lower bound; it gives no exact formula outside its cone.

## Replay

Run node verify.js, no packages. The verifier regenerates the 217 sweep transitions, verifies local inequalities and the complete tight graph enumeration (one simple initial-terminal path, 14 simple internal circuits), checks tight pump templates, and independently tests 9,261 literal single-cycle geometries. The sweep correspondence, removal argument, and arbitrary repetitions are hand proofs. No Lean claim.
