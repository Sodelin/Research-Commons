# Gardner fourteen-center switch: four-line anchor with an extreme five-line transverse view

**Claim.** On Gardner's fixed nonharmonic unordered \(t=5\) menu, no signed finite atomic switch with fourteen distinct centers and both sign sizes seven can have one four-line view and a five-line view whose slope is extreme among the three directions transverse to the four-line view. In particular \(7,5,5,4\) is impossible (one of its two five-line directions is extreme), without convex separation or constraints on the absolute weights beyond strict positivity. The same support calculation actually applies to any fourteen distinct centers with vanishing projections and with both remaining line counts at most seven, regardless of sign sizes.

Let \(x\) be the four-line form, with increasing levels of gaps \(A,B,C>0\); take \(y\) for the extreme five-line form. The transverse forms are \(y+s x\). If necessary negate \(y\) and rescale other forms by signs, so their ordered slopes are \(0<a<b\), including zero. After scaling \(x\) take \(a=1,b=t>1\); for Gardner's unordered parameter the only possibilities under this ordering are \(t=5\) and \(t=5/4\) (the cross-ratio orbit is \(5,1/5,-4,-1/4,4/5,5/4\)). The tighter four-row cofactor result gives upper slopes \(0,-1,-t\) and lower \(-t,-1,0\) on the \(x\) rows. Set the first lower height to zero and call the first upper height \(H>0\). The two height vectors are
\[
 U=(H,H,H-B,H-B-tC),\quad
 Q=(0,-tA,-tA-B,-tA-B).
\]
No convex-hull sign-phase fact is used: each row has strictly ordered heights because it contains distinct centers of both signs, and the cofactor slopes follow from vanishing projections.

The outermost \(y\)-levels are \(H\) and \(-tA-B\), with exactly three intermediate levels. The pairs \(Q_1<Q_0\) and \(U_3<U_2\) are strictly intermediate; index each intermediate by its rank \(1,2,3\). The number of available grid cells in the four \(x\)-rows, assuming each permissible \(y\) level between its extremes is used, is
\[
(5-r(Q_0))+(5-r(Q_1))+(r(U_2)+1)+(r(U_3)+1)
=12+r(U_2)+r(U_3)-r(Q_0)-r(Q_1)\le14.
\]
Indeed each upper sorted pair's rank sum is at most five, each lower pair's at least three. Since there are fourteen distinct centers, equality holds, forcing \(r(Q_1)=1,r(Q_0)=r(U_3)=2,r(U_2)=3\). Thus \(U_3=Q_0=0\), \(H=B+tC\), and every allowed cell is occupied. With \(x\) levels \(0,A,A+B,A+B+C\) and \(y\) levels
\[
(-tA-B,\,-tA,\,0,\,tC,\,B+tC)
\]
the four rows therefore occupy respective zero-indexed \(y\)-level sets
\[
(2,3,4),\quad (1,2,3,4),\quad (0,1,2,3),\quad (0,1,2).
\]
This leaves just three positive geometric gaps, independent of signs and weights.

## Exact finite projected-level counts

For each candidate \(t=n/d>1\), multiply all projected values by \(d\). In each of the two remaining forms \(y+x,y+t x\), each of the fourteen values is a fixed integer linear form in \((A,B,C)\). A coincidence can occur only at a homogeneous linear equation, except that identical coefficient vectors are always coincident. Compute all such difference vectors for each form, keep only those with both a positive and negative entry (the others cannot vanish at positive \(A,B,C\) unless identically zero) and divide by gcd up to sign to identify the distinct hyperplanes. In the positive projective parameter domain these are lines. Their coincidence data are constant away from all lines, on any one line away from intersections, or at one of their intersections. Count possible values as follows:

* Off all lines two projected values agree only if their full coefficient vectors agree.
* On one line outside intersections, they agree if their coefficient difference is parallel to the line's coefficient vector, including zero.
* At an intersection, evaluate all projected values on a cross product of the two line coefficient vectors, keeping only strictly positive projective points. Repeated intersections are deduplicated by primitive vector.

Parallel-test and point evaluation are exact integer operations. The standalone `verify-four-extreme-five.js` does this for \(t=5\) and \(t=5/4\). It finds respectively 34 or 31 lines and 182 or 165 distinct positive intersections. The two projected level counts off all lines are \((12,12)\), and across the one-line and point strata the minima are respectively eight for \(y+x\) and six for \(y+t x\). More strongly, there is no stratum on which both counts are at most seven: whenever \(y+t x\) has six or seven, \(y+x\) has twelve or eleven, respectively. In particular no additional five-line direction is possible, and with seven labels of each sign no switch at all fits these line-count constraints. All steps ran exactly with BigInt in hosted V8; no coordinate samples or tolerance tests are used.

This is a fixed-menu obstruction conditional on the extreme orientation of the chosen five-line form, and it fully excludes any profile with two five-line forms and a four-line form (at least one of the two is extreme). It does not claim to exclude 7,5,5,5 or a four-line form with just one five-line form that is middle among the transverse slopes.
