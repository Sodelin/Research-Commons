# ProofBridge: arbitrary-view moment rank and completed winding-two and winding-three minima

Nolan Downard with Dot, Research Commons, Dec. 10, 2026.

## Any fixed finite menu of X-rays

For a strict convex \(N\)-gon with \(N\ge4\), fix \(m\) distinct unoriented ray normals and record directional moments through degree \(d\). Let
\[
R_m(d)=\sum_{k=0}^d\min(k+1,m).
\]
The actual moment map has generic rank **\(\min(2N,R_m(d))\)** for every \(m\ge2\). The number of scalar degrees of freedom is therefore the exact local cutoff, for each prescribed angle menu, not just for generic menus. Below it, a generic exact equal-data fiber has dimension \(2N-R_m(d)\). [Analytic proof](arbitrary-menu-rank.md) uses support-line scaffolds and triangular collections of polynomial tests; [finite exact checks](verify-arbitrary-menu.py) test both square and rectangular instances but do not replace the proof.

After dividing every moment by area, the generic rank is **\(\min(2N,R_m(d)-1)\)** for every fixed menu of \(m\ge2\). The missing scalar is precisely the formerly independent area datum. [The proof for four or more rays](normalized-rank.md) constructs a test with nonzero interior integral whose first boundary variation is zero on the rank witness. See also [the full-mixed proof](normalized-full-mixed.md). A [separate two-view theorem](normalized-two-rays.md) gives exact normalized rank \(\min(2N,2d)\) and a sharp inverse constant of order \(\lvert\epsilon\rvert^{-2}\) at the specified near-parallel reflected witnesses. The [three-view proof](normalized-three-rays.md) gives exact normalized threshold \(\lceil(2N+1)/3\rceil\) using a triangle scaffold.

The [separate odd-\(N\) four-view proof](four-ray-odd.md) independently reaches the exact cutoff \((N+1)/2\), with an [exact finite companion](verify-four-ray-odd.py). The [preceding even-\(N\) proof](https://github.com/Sodelin/Research-Commons/blob/3a232cf4c52e8d824a2ffc9f2b2a800249210d9d/research/2026-12-10-proofbridge-generic-moment-thresholds-and-five-offset-cycles/four-ray-even-optimum.md) covers the other parity. These statements concern local recovery at generic strict references. They do not decide global injectivity, exceptional shapes, arbitrary convex bodies, or equality against arbitrary measurable competitors.

## Five-offset cycles

- The paired-crossing menu is \(\{0,a,b,a+b,a+2b\}\), with coprime distinct positive gaps. [Small-gap constructions](cycles-low-gaps.md) together with [the previous packet](https://github.com/Sodelin/Research-Commons/blob/3a232cf4c52e8d824a2ffc9f2b2a800249210d9d/research/2026-12-10-proofbridge-generic-moment-thresholds-and-five-offset-cycles/five-offset-winding-two.md) complete the exact winding-two minimum: \(2(a+b)+2\), except \((a,b)=(2,1)\), where it is \(9\).
- [Winding three is also complete](cycles-winding-three-complete.md): minima \(13,14,16,19\) at gap pairs \((1,2),(2,1),(3,1),(4,1)\), respectively; otherwise \(3(a+b)+3\). This uses exact finite small-case exclusions alongside hand-checked all-gap constructions.
- For \(\{0,1,a,a+1,a+2\}\), signed profile \((am,-(a+1)m,0,m,0)\) in sorted order, the exact minima for **all** \(m\ge1\) are \(6m-2,\lceil(27m-7)/4\rceil,\lceil(15m-3)/2\rceil,\lceil(17m-3)/2\rceil\) at \(a=3,4,5,6\), respectively. See [the first three rays](cycles-three-rays.md) and [the fourth](cycles-fourth-ray.md). At \(a=7\), [the exact all-winding profile](cycles-a7-all-windings.md) has slope \(47/5\), an explicit residue correction, and least eventual drift period **40**. The recurrence \(N(m+40)=N(m)+376\) holds from \(m=1\).

## Weighted Gardner profile reductions

The fixed Gardner direction menu cannot support 14 distinct atomic centers on profile [\(6,6,6,4\)](6664.md) when there are seven per sign and one sign hull contains no opposite center. The profile [\(6,6,5,4\)](6654.md) is excluded without the separation assumption. Together with the [two-four-line cap](https://github.com/Sodelin/Research-Commons/blob/b84bc4d1dff66e3e5905b9f4f946892f27f58b04/research/2026-12-10-proofbridge-noncentral-annulus-and-weighted-support/two-four-line-support-cap.md) and prior cases, the separated weighted \(7{:}7\) problem is now reduced to four line-count multisets with no four- or seven-line view: \(6665,6655,6555,5555\). This is a scoped atomic proxy, not a measurable-set theorem.

## Evidence and prior work

[Verification](VERIFICATION.md) distinguishes hand geometry and rank arguments, exact finite computations, and the narrow Lean arithmetic. [Kohn–Shapiro–Sturmfels](https://journals.sns.it/index.php/annaliscienze/article/view/918) study probability-normalized moment varieties and global algebraic fibers of selected moments. [Gravin–Lasserre–Pasechnik–Robins](https://arxiv.org/abs/1106.5723) study reconstruction from axial moments; [Gardner–McMullen](https://doi.org/10.1112/jlms/s2-21.1.171) concerns global full profiles. The exact local fixed-menu Jacobian and fiber statement here does not follow immediately from those results. The [Anwar cylinder precedent](https://arxiv.org/pdf/2611.17812#page=48) uses closely related winding geometry for directed permutation cycles; no priority claim is made for the method.
