# Sharp degree thresholds for finite old-spline designs with centered raw18

Fix the quartic \(K\) and old level normals \(x,y,2x+y,-x+2y\). A design may choose finitely many old-profile tests, each a finite piecewise polynomial of its own old level and of degree at most \(d\) on every piece, and centered ordinary raw eighteenth moments at finitely many new normal lines. Count new directions, not how many scalar aggregates of their readings are reported.

**Results.** For unrestricted measurable competitors, the minimum old degree cap permitting recovery from some such finite design is exactly **10**. The new-line counts supported by the proof are:

| Old piece degree cap \(d\) | Necessary new lines | A sufficient new-line count |
|---|---:|---:|
| \(d\le9\) | no finite count works | — |
| \(10,11\) | 10 | at most 16 |
| \(12,13\) | 8 | at most 16 |
| \(14,15\) | 6 | at most 16 |
| \(16,17\) | **4** | **4** |
| \(d\ge18\) | **2** | **2** |

The middle gaps are not claimed sharp. These are finite-information results, **not** an answer for the original full old profiles plus one centered raw18. The impossibility rows yield actual measurable ties and already apply within sufficiently small boundary patches of the quartic. They work for any finite bank and every specified direction menu of the stated sizes. The upper rows choose a bank and menu.

## Lower bounds: the high-degree divisibility constraint

Work in a small open true boundary-crossing disk avoiding the bank's finitely many break lines. All its features there are polynomial. The finite-dimensional one-patch separation argument in centered-raw18-no-finite-old-spline-compression.md implies: if there is no actual measurable tie supported in this disk, there is a **nonzero** weak K-sign linear combination of the measured features on this disk. Indeed if zero were in the relative interior of the sign-box moment image, opposite realizable vectors would produce a nonzero legal density with zero data, and finite-scalar purification would give an indicator tie. Otherwise a supporting hyperplane gives the weak sign, and, restricting to the span of the feature values, it is not identically zero.

The weak sign polynomial \(P\) vanishes along the true oval arc and hence is divisible by \(Q\). Write \(P=QR\). If \(P\) had only old terms, \(DP=0\) would force \(R=0\) by all-degree invertibility of \(R\mapsto D(QR)\); that invertibility and the oval's polynomial divisibility are proved in finite-spline-boundary-obstruction.md. Thus for \(d<18\) the top homogeneous piece \(F\ne0\) is a real combination of the selected centered eighteenth powers and \(P=F+\) terms of degree at most \(d\). After the invertible shape chart let \(U=Q_4=a^2b^2\), \(J=Q_2=-A^2(a^2+b^2)\) and \(C=Q_0=A^4-100\). Put \(A_i=R_{14-2i}\) for the even homogeneous pieces and \(A_{-1}=0\), so \(F=U A_0\). Vanishing of the next \(j\) even degrees above \(d\) gives
\[
 U A_i+J A_{i-1}+C A_{i-2}=0,\quad i=1,\ldots,j .
\]
Inductively \(U^i A_i=T_i A_0\), with \(T_0=1,\ T_1=-J,\ T_i=-JT_{i-1}-CU T_{i-2}\). Since \(T_i\equiv(-J)^i\bmod U\) and \(J\) is coprime to \(U\), one has \(U^j\mid A_0\), hence \(U^{j+1}\mid F\). For \(d\le9\) one needs \(U^5\mid F\), impossible at degree 18. For \(d=16/17,14/15,12/13,10/11\) one needs \(U^k\mid F\) for \(k=1,2,3,4\), respectively.

For \(k\le4\), no nonzero real combination of at most \(2k+1\) distinct eighteenth powers is divisible by \(a^{2k}b^{2k}\). If all shape slopes \(t_i\) are finite, absorb the \(a\)-coefficient into weights \(w_i\). The condition gives zeros of \(\sum w_i t_i^j\) at \(j=0,\ldots,2k-1\), and also at \(j=18\). At most \(2k\) finite slopes are ruled out by Vandermonde. At exactly \(2k+1\), the low-moment nullspace is one-dimensional and is spanned by the divided-difference weights for order \(2k\) on the distinct nodes. Their value on \(t^{18}\) is nonzero: otherwise a degree at most \(2k-1\) polynomial would agree with \(t^{18}\) at all \(2k+1\) nodes. Its difference has at least two zeros of the \((2k-1)\)st derivative by Rolle, but that derivative is strictly increasing because the \(2k\)th derivative of \(t^{18}\) is nonnegative and positive except at most at zero. If one chosen slope is infinity, its power is \(b^{18}\); the remaining at most \(2k\) are killed by the low-order constraints, then the top \(b^{18}\) coefficient must vanish. This proves lower counts \(2k+2\). The d≥18 lower bound of two is the all-angle finite-compression obstruction.

## Exact upper designs

For \(d=16,17\), use the **four** new forms \(a,b,a+b,a-b\) and their centered eighteenth moments, with known scaling if using unit normals. The explicit aggregate polynomial
\[
 F=(a+b)^{18}+(a-b)^{18}-2a^{18}-2b^{18}
\]
is divisible by \(U\). For \(k=2,3,4\) use instead
\[
 F_k=a^{2k}b^{2k}(a^2+b^2)^{9-2k},
\]
divisible by \(U^k\). Each \(F_k\) is a symmetric-even degree-18 binary form in shape coordinates. Write \(G_t=(a+tb)^{18}+(a-tb)^{18}+(b+ta)^{18}+(b-ta)^{18}\). The five \(G_t\) with \(t=0,1,2,4,5\) span that symmetric-even space by exact 5-by-5 inversion checked in the replay. There are two lines for \(t=0\), two for \(t=1\), and four each for \(t=2,4,5\), totaling 16 distinct lines, all new (also exact in the replay). Thus the aggregate \(F_k\) is read as a linear combination of these centered raw eighteenth moments.

For each of the four displayed aggregates \(F\), choose a positive normalization constant \(c_0\) and solve \(D(QR)=c_0 DF\) by the exact homogeneous coefficient recurrence. Then \(QR-c_0 F\) is an old polynomial ridge sum. Because \(U^k\mid F\), the highest \(k\) even homogeneous pieces of \(QR\) agree with those of \(c_0F\). For detail \(A_0=c_0F/U\), and the formal expressions \(T_i A_0/U^i\) are polynomials for \(i=0,\ldots,k-1\); the resulting partial solution cancels exactly the top \(k\) even product differences. By invertibility of the descending \(D\) homogeneous equation the actual \(R\) has those same pieces. Thus the residual old ridge correction has degree at most \(18-2k\). The polynomial kernel of \(D\) has the degree-by-degree old power basis, so the correction itself has a decomposition using univariate old polynomials of that same degree.

Use the finite old support-strip bins and ten polygon step guards exactly as in frozen-polygons-sixteenth-repair.md. They require only finite piecewise-constant old tests: the support bounds and the sums of violated-edge indicators have equality with \(K\) as soon as their defining old bins are measured. The weak-sign step arguments then force discrepancy onto the established unmasked arms. The score multipliers in this note are strictly positive there, from standalone exact Bernstein replay, using quarter-turn invariance of the displayed \(F\), \(Q\), and \(D\). Replay receipts (nodes/depth, positive leaves/masked) for the four-line aggregate and the three \(F_k\) designs:
- four-line: 37/10, 11/8 (the chosen normalized multiplier exceeds 10);
- \(k=2\): 37/10, 11/8;
- \(k=3\): 43/12, 13/9;
- \(k=4\): 87/14, 25/19.

Add the required four old polynomial correction integrals to the step guards, all with degree within the chosen cap. If a competitor also matches the selected new readings, the pairing with \(QR\) is zero by the measured polynomial identity; it is positive on any nonzero supported sign disagreement. This proves the upper designs. For \(d\ge18\), use the audited pair containing any prescribed new normal, with finite old step and support tests and polynomial correction of degree at most 18 (no exterior degree-20 extension is needed for this degree-capped design).

Hand proof plus standalone exact finite JS coefficient and Bernstein replay, not Lean-compiled.


**Optional old test count.** In d≤17 upper designs, add a large multiple of the sum of all ten polygon weak sign steps and the two negative oblique exterior-strip indicators to the score QR on the axial box. Where any step is nonzero, all nonzero steps have the K-sign and at least one has unit magnitude, so a finite large multiplier fixes the sign; where all are zero the verified active-arm R applies. Absorb the step sum in the four univariate old correction polynomials and use just two more axial exterior zero bins to impose the box. Thus six finite old scalars suffice, with the same degree cap. For d≥18 the companion two-ray upper requires only four old tests, one per old direction and each degree≤18, by the axial exterior penalties in centered-raw18-sharp-two-line-finite-old-design.md. No lower bound on old scalar counts is asserted.

**Full angular spectrum corollary at d≤9.** The impossibility persists if the entire centered raw18 angular function is supplied, not just a finite number of new directions. Choose any 19 distinct projective evaluation directions; the local measurable tie above matches all nineteen. A homogeneous binary polynomial of degree 18 is determined by those evaluations (Vandermonde in a chart), so this wrong competitor's centered raw18 moments agree with K at every direction. The finite degree-capped old bank is still essential to the statement.
