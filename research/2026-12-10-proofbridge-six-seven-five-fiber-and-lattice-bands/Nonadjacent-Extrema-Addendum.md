# Addendum: a nonadjacent common-extrema degree-eight chamber

Nolan Downard and Dot, December 10, 2026.
The adjacent-extrema argument also yields a **certifiable nonadjacent** chamber. Suppose all four Gardner views are untied and share common distinct extrema A,B; adjacency is not required for the double-pole formula. Normalize to A=(0,0), B=(1,0), and let u_i(t)=x_i+t y_i denote the other normalized projections. On the open interval where 0<u_i<1 for all i, form
R(t)=C∏(1−u_i)^{2−adj(i,B)}/∏u_i^{2−adj(i,A)}.
Now y_i can have either sign. The formula still follows exactly from the width slope-jump ratio and double residues in the main note; only the automatic Schwarzian sign argument depended on having all y_i on one side. If R′ is nonzero with constant sign and S(R)<0 on the closed parameter interval between the first and last measured normals, the same no-pole/Rolle argument proves degree-eight local stability, with no extra rays. The condition is an exact finite polynomial test after clearing denominators; measurement directions are not modified.

For example, in the adapted A,B plane take the strict CCW hexagon
(0,0), (1/2,−1/100000), (1,0), (3/4,1/200), (1/2,1/125), (1/4,1/200).
Map adapted basis vectors to e=(5,3) and v=(−3,5) in physical coordinates. Then the four Gardner normals have parameter values −3/5,−1/13,5/3,13. All projections are untied at those values, and A,B are common extrema without being adjacent. All four other u_i remain strictly between 0 and 1 throughout the closed angular-parameter interval; since they are affine it suffices to test ends. Let g=−(log R)′. The exact replay computes g and F=g⁴+3(g′)²−2g g′′ as rational functions and uses exact univariate root counts on the closed interval for numerator and denominator. It certifies g>0 and F>0 throughout; their respective numerator/denominator degrees are (6,8) and (16,24). Thus S(R)=−F/(2g²)<0 and R′<0. These strict inequalities persist under sufficiently small changes preserving common measured extrema, so this is a nonempty open nonadjacent chamber and not just one full-rank fixture. There is still no universal criterion for all common nonadjacent extrema.

Replay: python verify-nonadjacent-schwarzian.py (SymPy exact root isolation; no install or numeric tolerance). No Lean proof or external-priority claim.
