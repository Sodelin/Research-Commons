# Sharp cap-free block modulus for the calibrated simplex rays

For the calibrated \(d\) facet-to-apex rays of an oriented \(d\)-simplex, with normalized moments \(1,2,3\), every convex competitor of sufficiently small residual \(\delta\) is within
\[
O\!\left(\delta^{1/(d+1)}\right)
\]
in Hausdorff distance of a partition block simplex. This exponent is **sharp for the global alternative** (already near the full-dimensional reference), and requires neither a vertex cap nor a positive volume floor. At a fixed positive volume floor only the reference branch remains for small residual. This is not a claim of sharpness on each degenerate branch separately.

The new step removes the section-dimension loss from high endpoint truncation by fitting a *virtual cone*, then bringing its apex back to a true support point. We use [Diskant's quantitative relative inradius inequality](https://www.mathnet.ru/eng/dan/v213/i3/p519) for convex sections, and the companion [mass-matched tangent-cone estimate](simplex-tangent.md) and [weighted block peeling](simplex-peeling.md).

## 1. One-variable input

In a given calibrated coordinate, the reference density is \(d(1-t)^{d-1}\) on \([0,1]\). The tangent-cone estimate fits a normalized cone density \(g\) with endpoints \(A=O(\delta)\), \(B=1+O(\delta)\), so its root is affine on \([A,B]\) and \(f\le g\) there. If \([a,b]\) is the actual support,
\[
a\le A,\quad A-a=O(\delta^{1/(d+1)}),\qquad
b\le B,\quad B-b=O(\delta^{1/d}).
\]
In the fitted coordinate \(r=(t-A)/(B-A)\), its relative deficiency \(z=1-f/g\) satisfies \(z(\eta)\le C\delta/\eta^2\) for small \(\eta>0\), and \(z=O(\delta)\) at fixed interior coordinates bounded away from 0 and 1. These were obtained from the one-signed skew influence primitive and its weighted transport estimate, not assumed from an \(L^\infty\) density approximation.

Put \(k=d-1\), \(\eta=\delta^{1/(d+1)}\). Choose \(t_0=A+\eta(B-A)\), \(t_1=A+\tfrac23(B-A)\), and \(t_m=(t_0+t_1)/2\), all inside actual support for small residual. The relative density deficits at these heights are at most \(C\eta^k\); indeed \(\delta/\eta^2=\eta^{d-1}\). Let \(K_j\) be the corresponding \((d-1)\)-dimensional convex sections in a common transverse coordinate space and \(V_j=|K_j|\). Their size roots \(V_j^{1/k}\) differ relatively by \(O(\eta^k)\) from a single positive multiple of \(B-t_j\), with all three size roots comparable. The absolute volumes may be arbitrarily small.

## 2. Quantitative homothety at two sections

Convexity gives \(\tfrac12(K_0+K_1)\subset K_m\), while Brunn–Minkowski bounds its volume from below by \(((V_0^{1/k}+V_1^{1/k})/2)^k\). Thus the relative Brunn–Minkowski deficit of this weighted pair is \(O(\eta^k)\), by the near-affine size roots. Rescale \(K_1\) to match \(V_0\), changing the normalized combination weights by only a bounded factor (both weights stay uniformly inside \((0,1)\)). The equal-volume rescaled pair has the same \(O(\eta^k)\) relative weighted deficit.

Here is the precise mixed-volume consequence used. For equal-volume \(k\)-bodies \(E,F\), volume \(V\), the weighted Minkowski-sum polynomial has all mixed coefficients at least \(V\) by Aleksandrov–Fenchel. A relative deficit \(O(\eta^k)\) at weights bounded below therefore gives \(V_1(E,F)/V-1=O(\eta^k)\) and \(V_1(F,E)/V-1=O(\eta^k)\) separately. Diskant's relative inradius bound, in volume-one units, reads
\[
r(E,F)\ge V_1(E,F)^{1/(k-1)}
-\bigl(V_1(E,F)^{k/(k-1)}-1\bigr)^{1/k}.
\]
Hence both relative inradii are at least \(1-C\eta\). They yield translations of scaled inclusions \((1-C\eta)F+t\subset E\subset(1+C'\eta)F+u\). Put the origin in \(F\); comparison of the inclusions in every support direction bounds \(\|t-u\|\) by \(C''\eta\,\operatorname{diam}F\). Thus the pair is Hausdorff \(O(\eta)\)-close after one translation, in the original bounded-diameter units. No common absolute inradius or volume is required. For \(k=1\) the equal-length sections are intervals, and the assertion is exact without Diskant.

Restoring the two original section sizes proves
\[
K_1=\lambda K_0+(1-\lambda)v+O_H(\eta),\qquad
\lambda=(B-t_1)/(B-t_0),
\]
for some bounded transverse vector \(v\). Here the change from the actual homothety ratio to \(\lambda\) is \(O(\eta^k)\) by the size roots. The vector is bounded since \(1-\lambda\) stays bounded below and all sections have bounded positions.

## 3. Virtual cone extrapolation and a genuine apex

Define the virtual cone \(C\) with base \(K_0\) at \(t_0\), transverse apex \(v\) at level \(B\), and corresponding homothetic sections \(C_t\). We have \(Q_{t_1}=C_{t_1}+O_H(\eta)\) and \(Q_{t_0}=C_{t_0}\). The midpoint mixture \(M=\tfrac12(K_0+K_1)\) is therefore \(O(\eta)\) close to \(C_{t_m}\). It is contained in \(Q_{t_m}\), with relative missing volume \(O(\eta^k)\) by the same Brunn–Minkowski bound. A point of \(Q_{t_m}\) at transverse distance \(h\) from \(M\) supplies a homothetic copy of the whole section of ratio \(c h\) lying outside \(M\) (diameter bounded); hence \(h^k\le C\eta^k\). Thus \(Q_{t_m}=C_{t_m}+O_H(\eta)\) too.

For a unit transverse direction \(u\), the sectional support \(h_{Q_t}(u)\) is concave in \(t\). For \(t\ge t_m\), extrapolate its upper bound from the secant through \(t_0,t_m\); for \(t\le t_m\), extrapolate back through \(t_m,t_1\). Since all gaps in these fixed comparison levels are bounded below, the affine virtual cone supports differ from these secants by \(O(\eta)\) uniformly on the actual support. Thus for all \(t_0\le t\le b\) we have \(Q_t\subset C_t+O(\eta)\mathbb B\).

At \(t=b\) the virtual section has diameter \(O(B-b)=O(\eta)\) and lies near \(v\). Any actual high support point \(p\in Q_b\) is therefore within \(O(\eta)\) of the virtual apex in full coordinates. The **genuine contained** pyramid \(\Pi=\operatorname{conv}(K_0,p)\) has sections \(O(\eta)\) close to the virtual ones for \(t_0\le t\le b\), because its affine apex shift is \(O(\eta)\) and the height span is bounded below. Points below \(t_0\) can be moved along the segment to \(p\) into the initial base by distance \(O(t_0-a)=O(\eta)\). Hence \(d_H(Q,\Pi)=O(\eta)\), as claimed, without requiring the virtual cone itself to be contained.

## 4. Apply every ray, and sharpness

Repeat in each calibrated coordinate. Their genuine contained pyramids have bases at \(O(\eta)\), tops at \(1+O(\eta)\), and \(O(\eta)\) Hausdorff error. The companion weighted base peeling therefore gives the global distance \(O(\eta)\) to the partition block simplex set. In a positive-volume reference neighborhood this is the reference simplex itself.

For sharpness cut the all-low vertex by depth \(t\) in the reference simplex and then axis-wise recenter/rescale to match the first two moments. The deleted cone has volume fraction \(O(t^d)\) and all its measured coordinates are \(O(t)\). Since the calibrated cubic skew influence vanishes at the low endpoint in every ray, the third moments change by only \(O(t^{d+1})\), with Taylor normalization error \(O(t^{2d})\). The recenter/rescale itself is \(O(t^d)\), while the removed vertex is at Hausdorff distance of order \(t\). This sequence stays far from every other block limit, so no stronger global alternative exponent is possible even at a positive volume floor (without a vertex cap). In \(d=2\) this agrees with the previous cube-root reference branch; the degenerate diagonal has the better square-root rate separately.
