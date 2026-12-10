# Explicit equal-disk measurable impostor in a nonvacuous centered raw18 repair class

Let \(K\) be the fixed quartic \(Q=(A^2-a^2)(A^2-b^2)-100\) on \(|a|,|b|<A\), where \(a=3x+y,b=x-3y,A=21/2\). The old full profile normals are \(x,y,p=2x+y,q=-x+2y\). Let \(h=1_K-1_E\), write planar points as \((1+r)z\), \(z\in\partial K\), and denote \(V=\int |r||h|\) and
\[
 B=\max_{\ell=x,y,p,q}\sup_t\frac{|(\ell_*m)((-\infty,t])|}{V},
\]
where \(m\) is the signed radial collapse of \(h\) to \(\partial K\).

**Theorem.** In the class of old-exact measurable competitors with disagreement supported in \(|r|\le1/100\) and \(B\le5\), the centered raw eighteenth moment at \(L=(5x+4y)/\sqrt{41}\) determines \(K\). More precisely every wrong such competitor has normalized defect
\[
 \frac{\int L^{18}h}{\Pi(L)}\ge (18)_4\,15940\,V>0,
 \qquad \Pi(u,v)=uv(2u+v)(-u+2v).
\]
For \(B\le4\) the same replay gives the stronger margin \(72752\). The class is **nonvacuous**: the explicit equal-disk competitor below matches the four old profiles, differs from K on area \(\pi/2^{20}\), lies in the strict collar, and has \(B<16/5\). Thus in this actual **restricted** class one centered raw moment along one new normal, not shifted or paired, distinguishes the target while the four old full profiles do not. This is not a proof for unrestricted arbitrary measurable competitors. No Lean-compilation claim.

## Explicit indicator witness

Take the following signed representatives, divide their coordinates by 128, and include all four quarter turns of each. Every point has unit weight.
\[
\begin{array}{r r|r@{\qquad}r r|r}
-483&102&-&-483&279&+\\
-468&57&-&-468&72&+\\
-453&27&+&-453&294&-\\
-438&-27&-&-438&294&+\\
-423&-72&-&-423&-57&+\\
-408&-102&+&-408&309&-\\
-354&-279&-&-354&324&+\\
-339&-324&-&-339&-309&+
\end{array}
\]
The direct exact old-level sums of weights are zero at every attained level; the companion replay rechecks this in all four directions. All 64 sites are distinct. Remove the disjoint equal disks of radius \(2^{-13}\) around the 32 positive sites and add the equal disks around the 32 negative sites. Disks are disjoint since the site grid has spacing \(1/128\), and the signs and collar position are verified below. This is the explicit measurable indicator \(E\), with symmetric difference area \(64\pi(2^{-13})^2=\pi/2^{20}\). Each old projected disk profile is a common function shifted by the corresponding projected center; hence the projection constraints cancel exactly. No purification is needed for this witness.

## Exact sign, support and CDF-balance verification

For every common translation \(w\) with \(|w_x|,|w_y|\le2^{-13}\), the switch replay checks:
1. Every translated positive site is strictly inside K and every translated negative site is strictly outside K. Its radial displacement has \(0<|r|<1/100\).
2. The sum of the 64 translated absolute radial displacements is strictly greater than \(5/16\).
3. In each of the four old directions, at most one translated intermediate interval covers any scalar interval of positive length.

In the third check an intermediate level runs between the physical site level \(\ell(z_i+w)\) and its collapsed boundary level \(\lambda_i\ell(z_i+w)\), where \(\lambda_i>0\) is the radial factor taking the site to \(\partial K\). The common scalar shift \(\ell(w)\) is subtracted from **all** endpoints before bounding overlaps. Then the physical endpoints are exactly the original \(\ell(z_i)\), and the collapsed endpoints are the expressions \(\lambda_i\ell(z_i)+(\lambda_i-1)\ell(w)\). Thus common physical endpoints remain synchronized; treating their uncertainties independently would overcount. The exact sweep combines events at identical positions and checks overlap between endpoints. The factor \(\lambda_i\) is evaluated from the inner quadratic root of \(Q(\lambda_i(z_i+w))=0\) in \(\lambda_i^2\), with directed rational intervals.

For any translated atomic switch, the radial dipole intermediate measure \(\rho_\ell\) from the CDF identity has unsigned density 1 on each corresponding nonzero-length scalar interval before normalization: the dipole weight \(|r_i||\ell(z_i^\partial)|\) divided by that interval's length is 1. The signs at positive/negative levels match the sign of the level. Hence the translated angular-collapse signed CDF sup is at most 1. To see this, the exact identity \(D\rho_\ell=-\ell_*m\) before normalization follows from radial integration by parts and the old null equality; the compactly supported BV density is the negative cumulative mass. The CDF ratio is therefore strictly below \(1/(5/16)=16/5\). Average the common translations over the radius-\(2^{-13}\) uniform Euclidean disk. After multiplying by the disk area, this average is exactly the signed union-of-disks indicator disagreement above. Signs are uniform on the two sides of K through the average, so \(V\) also averages without cancellation. The CDF bound remains \(B<16/5\).

## Nonvacuous conditional centered raw18 sign

This uses the finite collar CDF identity and maximum-envelope routing proved in radial-collar-cdf-max-envelope-reduction.md. With \(R_L\) the unique polynomial solving \(D(QR_L)=L^{14}\), the normalized centered raw18 defect is \((18)_4\int G_L |r||h|\) where \(G_L(z,r)=-Q((1+r)z)R_L((1+r)z)/r\) including its continuous value at zero. Bounded per-cell score deficits \((T-G_L)_+\) are charged to one old scalar interval through the exact intermediate pushforward. The induced scalar density is bounded by \(B\); its upper envelope cost uses a maximum over overlapping intervals, not a sum.

For this proof use \(\delta=1/100\), threshold \(T=300000\), 2048 cells per shape-angular chart and 16 radial subslabs. The standalone score replay computes directed interval bounds on the true oval root, \(-Q/r\), and \(R_L((1+r)z)\) in each subcell. It routes each deficit to one old nonzero-level interval enlarged for the corresponding radial subslab and integrates the four scalar envelopes by an exact endpoint sweep (the sign-reflected charts are correctly accounted for). The exact ceiling of the total pre-B envelope cost is \(J=56812\). Consequently
\[
 \frac{\int L^{18}h}{\Pi(L)(18)_4 V}\ \ge T-BJ\ \ge 300000-5(56812)=15940.
\]
The theorem uses no floating sign comparisons: directed interval operations use a common \(2^{80}\) denominator, and scalar-sweep integer products are at denominator \(2^{160}\). It is a single new centered normal in the stated nonempty class, with no unrestricted claim.
