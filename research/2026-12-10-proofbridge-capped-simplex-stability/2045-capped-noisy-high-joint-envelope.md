# Sharp capped joint modulus with noisy high supports

Fix a calibrated proper \(m\)-block branch, with \(2\le m<d\), and polytopal competitors of at most \(N\ge d+1\) vertices. Set
\[
k=d-m,\qquad
r=\min\!\left(m,\left\lfloor\frac{N-m}{k+1}\right\rfloor\right),\qquad
s=\min(d,N-d).
\]
If \(\Delta>0\) bounds the first-three normalized moment residual and \(T\ge0\) bounds the measured high-support errors for one representative in each block, then the sharp full Hausdorff envelope is
\[
\boxed{\ \Delta^{1/(r+1)}+\min\{T,\Delta^{1/s}\}\ }.
\]
All representative highs may be noisy. No angular restriction or positive volume floor. If \(m=1\) the sharp full envelope is \(\sqrt\Delta+\min\{T,\Delta^{1/s}\}\), using its earlier diagonal bounds. If \(m=d\) (the full reference branch) the sharp capped rate remains \(\Delta^{1/(s+1)}\) even for **exact** values of all highs, and therefore for every allowable high error budget.

## Proper branches

The established exposing-window cap estimate controls the all-low vertex by \(O(\Delta^{1/(r+1)})\). The unconditional outer directed error is \(O(\sqrt\Delta)\), absorbed by the same term. The actual representative high vertices approximate their blocks with error \(O(\sqrt\Delta+\max_i \tau_i)\); for the latter use both the observation \(\tau_i\le T\) and the sharp vertex-cap high law \(\tau_i=O(\Delta^{1/s})\). Taking convex hull completes the upper. On the single block, use the unconditional scalar low support and copy thickness to bound the origin by \(O(\sqrt\Delta)\), and the same actual high estimate.

For a proper branch with \(m\ge2\), the recently proved cap-compatible low cut at depth \(t\) has every high exact, positive volume, residual \(\Theta(t^{r+1})\), and origin gap \(\Theta(t)\). At \(r=1\) use its balanced affine low-vertex simplex. For \(m=1\), the balanced copy perturbation with transverse distance \(\Theta(\sqrt\Delta)\) already has every high exact, so supplies that full-error term without needing a directed low lower. Separately the sharp capped high law's edge-truncation family with \(s\) crossed edges has error \(\Theta(t^s)\), measured high discrepancy \(t\), and misses the corresponding representative high vertex by order \(t\); all other observed highs can be kept exactly one. The choices \(t=c\Delta^{1/(r+1)}\) (or \(c\sqrt\Delta\) if \(m=1\)) and \(t=c\min(T,\Delta^{1/s})\) in the respective examples prove the sum up to constants.

## Matching full-reference capped lower with all highs exact

The full-reference upper \(\Delta^{1/(s+1)}\) did not require support information. To see its original low-cut lower also keeps high supports exact, use the \(s\)-edge low cut with the other high vertices on the cutting plane, retaining all high vertices. For \(s\ge2\) the deleted mass is \(A=t^s\); each selected coordinate has deleted conditional mean \(\Theta(t)\), and each unselected marginal remains exactly the reference. For selected rows only, apply the affine scaling of factor \(1+A/d\) about one. This keeps its high support exactly one. It cancels the leading removed-mass term \(A M_j\) in each measured degree \(j=1,2,3\), since \(j(M_j-M_{j-1})=-dM_j\), leaving error \(O(t^{s+1})\) and of exact order \(t^{s+1}\) for \(j=1\). The affine adjustment is \(O(t^s)=o(t)\), so the origin gap stays of order \(t\), and the cap remains \(d+s\). For \(s=1\), use the balanced affine all-low displacement construction with \(m=d\), \(k=0\): the origin moves to all coordinates \(+s'\), each high remains 1 in its own row and is \(-s'/(d-1)\) in the other rows. All lows have zero row sum, so moment errors are of order \((s')^2\), while the origin gap is order \(s'\). This is a full simplex with all highs exact.
