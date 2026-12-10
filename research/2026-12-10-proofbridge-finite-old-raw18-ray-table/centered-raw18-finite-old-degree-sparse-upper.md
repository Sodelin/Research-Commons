# Sparser middle-degree upper designs for centered raw18

In the finite old-spline design of centered-raw18-finite-old-degree-hierarchy.md, the attainable upper ray counts can be tightened to **8 new lines at old degree 14/15**, **12 at 12/13**, and **16 at 10/11** (with the proven corresponding lower counts 6, 8, and 10 unchanged). These are upper designs, not sharpness claims for the middle rows. With degree 16/17 four is still exact, with degree ≥18 two exact, and degree ≤9 impossible.

Use the symmetric shape powers
\[
 G_t=(a+tb)^{18}+(a-tb)^{18}+(b+ta)^{18}+(b-ta)^{18}.
\]
For \(k=2,3,4\) form \(F_k=G_1+\sum_t c_t G_t\), taking respectively \(t\in\{0,2\}\), \(\{0,2,4\}\), or \(\{0,2,4,5\}\). Determine \(c_t\) by the rational \(k\)-by-\(k\) system
\[
 \sum_t (t^{2j}+t^{18-2j})c_t=-2,\qquad j=0,\ldots,k-1 ,
\]
with \(0^0=1\). These equations cancel the lowest \(k\) even monomials; symmetry cancels the highest \(k\), and odd monomials already vanish. Consequently \(F_k\) is divisible by \((a^2b^2)^k\). The actual rational coefficient tuples in increasing \(t\) order are
\[
 (39321/6554,-1/32770),
\]
\[
 (-947346975/10542944,-1205/7907208,1/537690144),
\]
\[
 (4093419564/1952297,-586480/860962977,524/6782708331,-31/16358296563).
\]
The groups \(t=0,1\) use two new centered raw18 lines each; each other chosen group uses four distinct new lines. The old menu is avoided, as checked exactly in the parent hierarchy replay for the full group list.

Take the unique multiplier with \(D(QR_k)=2^{-30}D F_k\). The high-degree recurrence in the hierarchy gives a residual \(Q R_k-2^{-30}F_k\) of degree at most \(18-2k\) and in the old polynomial ridge kernel. The same ten-polygon finite old step masks are applicable. The standalone companion replay solves the displayed systems and verifies divisibility, then gives strict positive unmasked-arm multiplier certificates, respectively 37 nodes/depth 10 (11 positive/8 masked), 43/depth 12 (13/9), and 87/depth 14 (25/19). Consequently each design with the corresponding bounded-degree finite old filters really determines the fixed \(K\) among arbitrary measurable competitors. No unrestricted full-old one-ray conclusion and no Lean-compilation claim.
