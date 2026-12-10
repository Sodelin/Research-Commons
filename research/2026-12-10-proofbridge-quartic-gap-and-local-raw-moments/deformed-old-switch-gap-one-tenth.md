# Exact old-exact measurable impostor with true-boundary gap at least 1/10
20:30 lane. A lower bound on the attainable robust gap for the fixed quartic; this is not an impostor matching a new raw high moment.

For positive t,u write \(a_*=u+2t,b_*=u+t,c_*=u,d_*=t\). Let \(J(x,y)=(-y,x)\), and write \(\mathcal O(p)=\{J^jp:0\le j<4\}\). Define
\[
 F=\mathcal O(-a_*,c_*)\cup\mathcal O(-b_*,-d_*),\qquad
 G=\mathcal O(-a_*,d_*)\cup\mathcal O(-b_*,-c_*).
\]
The resulting atom pattern varies routinely in both shape parameter u/t and common scale; at u/t=2 it is the canonical switch. Every selected old form has equal projected multisets between F and G for any t,u, even when some levels coincide. For x and y, both sides give the signed levels \(\pm a_*,\pm b_*,\pm c_*,\pm d_*\). For p=2x+y both sides give the signed levels of \(u-t, 3u+2t,2u+3t,u+4t\), by direct substitution; q=-x+2y follows from quarter-turn. Thus these are exact weighted atomic nulls of the four profiles with unit weights.

Take \(u=63/32,t=31/32\). The companion exact replay `deformed-old-switch-gap-one-tenth-replay.js` generates these 16 rational centres, verifies the four projected multisets and pairwise separation for equal gluing disks of radius \(1/500\), and proves that the Euclidean closed ball of radius \(51/500\) about each F centre is strictly inside K while the analogous ball about each G centre is disjoint from K. The ball classification is exact: start with the circumscribed rational square in displacement coordinates; discard a cell outside the ball by a rational lower bound on squared norm, or classify it by exact interval signs of \(Q=(A^2-a^2)(A^2-b^2)-100\) plus the two inner shape-square conditions. An outside classification may also use that a whole box is beyond a shape-square side. All other cells subdivide alternating coordinates. Quarter-turn symmetries reduce to four audited balls. Exact receipts (nodes, deepest depth): positive \((489,19),(1,0)\); negative \((167,17),(99,15)\).

Replace the eight positive-centre disks of radius \(1/500\) inside K by their eight equal negative-centre disks outside. The sixteen disks are disjoint and each one-dimensional pushforward is a translate of the same disk profile. Equality of old projected centre multisets therefore makes the new measurable E exactly old-equivalent. Difference area is exactly \(16\pi/250000=\pi/15625>0\). Triangle inequality and the certified larger balls give essential distance from the true boundary at least \(51/500-1/500=1/10\) throughout the symmetric difference. There is no approximation of old equalities.

Dependencies: the fixed explicit quartic target, not its prior degree-16/18 uniqueness packets. This witness only attains gap 1/10; it does not establish existence in the distinct raw18 conditional gap class (threshold 43/250). No claim of best possible robust gap or of a new component in the literature. Not Lean-compiled.
