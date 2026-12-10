# Sharp linear tilt obstruction for every rival in the old switch neighborhoods

Nolan Downard and Dot, December 10, 2026. Hand result for the two eight-center sets, smooth target and radius \(r=1/1000\) in the [published four-view example](https://github.com/Sodelin/Research-Commons/blob/f91f6c3dfe7645ea47b6c140cc7f88385e1ccefc/research/2026-12-10-proofbridge-two-view-bounds/README.md). The [published angular profile calculation](https://github.com/Sodelin/Research-Commons/blob/432f16d/research/2026-12-10-proofbridge-moment-and-flow-thresholds/Switch-Quantitative.md) dealt with one fixed disk flip; the lower bound here allows arbitrary patch shapes, weights, densities and finite measures inside the old neighborhoods. This is not a claim for other menus, neighborhoods, or arbitrary competitors in [Gardner Problem 2.8](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6).

Use F and G in their original increasing-x order:
- F: \((-4,2),(-3,-1),(-2,-4),(-1,3),(1,-3),(2,4),(3,1),(4,-2)\).
- G: \((-4,1),(-3,-2),(-2,3),(-1,-4),(1,4),(2,-3),(3,2),(4,-1)\).

Let \(\mu_F,\mu_G\) be finite nonnegative Borel measures supported on the respective unions of closed radius-\(r\) disks. Let \(W\) be the sum of their masses. For the normal-coordinate maps \(x,y,-x+2y,tx+y\), let \(E_j\) be the total variation norm (absolute variation, without halving) of the difference of the two projected measures, and \(E=\sum_j E_j\). Then for \(|t-2|\le 1/10\),
\[
E\ge \frac{999}{18820} W|t-2|\ge \frac{1}{19}W|t-2|.
\]
Thus equality of the four views at any nonzero such tilt forces both measures to vanish. The inequality applies to any measurable competitor differing only in these disks with the prescribed signs, with \(W\) equal to the area of its symmetric difference from the target. The exponent one in \(|t-2|\) is sharp at fixed \(W>0\).

## Isolated pairs and moment residuals

At \(t=2\), the old F-to-G permutations by view, indexed from zero, are
~~~
[0,1,2,3,4,5,6,7]
[6,7,3,2,5,4,0,1]
[2,6,7,4,3,0,1,5]
[3,0,1,5,2,6,7,4]
~~~
The old projected values are distinct with gaps at least one in each view. Under the fourth tilt each center moves by at most \(4/10\); every projected disk radius is below \(3r\). Each old projected value therefore still has a disjoint interval containing both disk projections of its pair, and no other pair. For example take the closed interval of radius \(403/1000\) around each old projected value in every view. For bounds on the actual measures' supports one can use
\[
L_0=L_1=4001/1000,\quad L_2=8003/1000,\quad L_3=8403/1000 .
\]
Here \(L_j\) bounds the absolute projected coordinate on every disk of view \(j\), even for the unnormalized maps.

Each edge of a matching graph joins the two disks in a pair. The sum of absolute disk mass mismatches over all edges of view \(j\) is at most \(E_j\), by disjoint intervals. The first three matchings already connect all disks: identify \(F_i\) and \(G_i\) using the \(x\)-matching, then use the tree edges \((0,6),(0,2),(6,1),(2,7),(0,5),(2,3),(5,4)\) from the next two matchings. The difference between any two disk masses is at most \(E\), by following a simple path and summing distinct bin errors. In particular each disk mass is within \(E\) of their average \(W/16\).

In each disk take the unnormalized planar first-moment vector of its positive measure. Antisymmetrize the eight vectors on each sign, replacing vector \(b_i\) by \((b_i-b_{7-i})/2\). The last four are then negatives of the first four. Let \(Y_i\) be the vertical coordinates of the first four antisymmetrized F moments. Define \(e_{ji}\), \(i=0,1,2,3\), to be the normal projection of the difference of the antisymmetrized F point and the antisymmetrized matching G point. All permutations commute with reflection of labels \(i\mapsto7-i\). Thus \(e_{ji}\) is half the difference of the two corresponding *unaltered* bin moment residuals. Since those eight bins are pairwise disjoint,
\[
\sum_{i=0}^3 |e_{ji}|\le L_j E_j/2.
\]
Here the factor \(1/2\) simply comes from pairing the reflected bins; the norm \(E_j\) itself is not halved.

## Exact dual combination

In view order, form the row multiplier vectors
~~~
q0 = (-2t, -t/2, t, -3t/2)
q1 = (-t, 1-2t, -t-2, 1)
q2 = (0, t/2, t, -t/2)
q3 = (2, 1, 0, 1).
~~~
Using the displayed pairing tables to expand the dot products gives
\[
\sum_{j=0}^3 q_j\cdot e_j=(t-2)(-Y_0-Y_1+Y_2-Y_3).
\]
This is an identity for arbitrary moment vectors. The [exact integer replay](local-linear-check.js) clears the factor two and checks each degree-at-most-two coefficient identity. On \(19/10\le t\le21/10\), the maximum absolute entries of \(q_j\) are bounded by \(21/5,41/10,21/10,2\), respectively. Multiplying each by \(L_j/2\) gives a bound of \(841/100\) for every view. Hence the absolute value of the left side is at most \((841/100)E\).

The vertical coordinates of the first four old F centers are \((2,-1,-4,3)\). If \(a_i\) is the average of the masses in F disk \(i\) and its antipodal disk, then \(Y_i\) differs from \(a_i F_{i,y}\) by at most \(r a_i\). Each \(a_i\) is within \(E\) of \(W/16\), and their sum is at most \(W/2\). Since \((-1,-1,1,-1)\cdot (2,-1,-4,3)=-8\), it follows that
\[
|-Y_0-Y_1+Y_2-Y_3|\ge W/2-10E-rW/2=(999/2000)W-10E .
\]
Combining and moving the \(10|t-2|E\) term to the right gives the result, using \(841/100+10|t-2|\le941/100\). No positivity assumption is needed on the lower bound before rearranging.

For sharpness take the original positive and negative disk area measures. The first three errors are zero, and after normalizing \(tx+y\) the eight matched pairs shift by \(|t-2|\) times the absolute horizontal center displacement divided by \(\sqrt{1+t^2}\). These eight absolute displacements sum to 16. The disk's common chord density has total variation \(4r\), and the L¹ shift error of such a function is at most total variation times displacement. Thus \(E\le 64r|t-2|\) for this pair at fixed \(W=16\pi r^2\). There is no similar claim for rivals modifying other regions.
