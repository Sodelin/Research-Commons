# Lower examples and rank filling

## High-cap clip

In the usual simplex let \(x_1,\ldots,x_d\) be its visible barycentric coordinates and \(x_0=1-\sum_{i=1}^d x_i\) the remaining coordinate. For each coordinate index \(j\), denote by \(r(j)\) its block representative. Define the affine map \(T_s\) by
\[
(T_sx)_r=x_r\quad(r\text{ representative}),\qquad
(T_sx)_j=x_{r(j)}+s\left(x_j-\frac{1-x_{r(j)}}d\right)
\quad(j\text{ not a representative}).
\]
In coordinates ordered with representatives first its determinant is exactly \(s^{d-m}\), since the representative block is the identity and the nonrepresentative-to-nonrepresentative block is \(sI\). It converges uniformly to the copying projection \(T_0\), with image of the simplex exactly the desired block simplex.

For the uniform law on the full simplex, conditional on \(x_r\) the \(d\) remaining barycentric coordinates (including \(x_0\)) are exchangeable and sum to \(1-x_r\). Thus the term \(x_j-(1-x_r)/d\) has conditional mean zero. For each nonrepresentative row, Taylor expansion of its measured power \(k=1,2,3\) shows that the order-\(s\) contribution vanishes; its normalized moments differ from those of the single copied reference coordinate by \(O(s^2)\). Representative rows are unchanged.

Now choose a representative \(r_0\), remove the high cap \(x_{r_0}>1-t\) from the source simplex, and let \(Q_t\) be the image of the remainder by \(T_s\), with \(s=t^{d/2}\). The removed fraction is \(t^d\). Removing it changes all bounded moments by \(O(t^d)\), in addition to the already established \(O(s^2)=O(t^d)\) perturbation. Conversely the measured first moment at \(r_0\) changes exactly by
\[
-\frac{d}{d+1}\,\frac{t^d(1-t)}{1-t^d},
\]
because the cap is a ratio-\(t\) homothet about the high vertex, where its average coordinate is \(1-dt/(d+1)\). Hence the actual combined residual satisfies \(\delta_t\asymp t^d\).

The \(r_0\)-coordinate support of \(Q_t\) is exactly \(1-t\), giving Hausdorff distance at least \(t\) from the block simplex in calibrated coordinates. Clipping and the map perturbation give an upper bound \(O(t+s)=O(t)\). Finally
\[
|Q_t|=\frac{1-t^d}{d!}\,s^{d-m}\asymp
\delta_t^{(d-m)/2}.
\]
For any nontrivial block the corresponding difference support has size of order \(s\): the source vertex \(e_j\) for a chosen nonrepresentative \(j\) remains after the high-cap clip; at it \(x_j-(1-x_{r(j)})/d=1-1/d\). Thus the same family saturates transverse thickness as well. This is an anisotropic statement about exact directional moments and prescribed block branches, not a claim for arbitrary fixed menus.

## Representative-sum excess



Assume \(m\ge2\) and choose two distinct representative indices \(i,j\). Use the ordinary source simplex with barycentric coordinates \(\lambda_0,\lambda_1,\ldots,\lambda_d\). For small \(s>0\) map its coordinates into the prescribed branch as follows:
\[
X_i=\lambda_i+s(\lambda_j-\lambda_0),\qquad
X_r=\lambda_r\ \ (r\ne i\text{ representative}),\qquad
X_q=X_{r(q)}+s^2\lambda_q\ \ (q\text{ nonrepresentative}).
\]
The affine map is invertible: subtract the representative row from each nonrepresentative row, making its row \(s^2\lambda_q\); the remaining representative block has determinant \(1+s\), from the coefficient of \(\lambda_i\) in \(X_i\). Thus the full determinant is \((1+s)s^{2(d-m)}>0\). It converges to the desired copying map.

Every \(X_r\) achieves its maximum one at its own representative source vertex, and is strictly less than one at all other vertices (for the modified row, its other values are \(s,-s,0\)). Each nonrepresentative row also achieves one at its block representative vertex, with all other values still below one for small \(s\). Hence all measured high supports equal one exactly.

Conditional on \(\lambda_i\), the other \(d\) barycentric coordinates are exchangeable. Therefore \(s(\lambda_j-\lambda_0)\) has conditional mean zero; its first variation in every measured power of \(X_i\) vanishes, and its second raw moment residual is exactly \(s^2\mathbb E[(\lambda_j-\lambda_0)^2]>0\). Other representative rows are unchanged, and nonrepresentative rows add only a uniformly \(O(s^2)\) perturbation to a representative. Thus the actual residual is \(\Theta(s^2)\).

At the source vertex \(e_j\), the image has representative coordinates \(X_j=1,\ X_i=s\), with the other representatives zero. The representative sum is \(1+s\), while it is at most one anywhere in \(S_\pi\). This gives outer directed distance \(\ge s/\sqrt m\), proving sharpness. For the single block, the [single-block affine simplex](#single-block-affine-simplex) fixes every high support and attains transverse difference of order \(s\) at residual \(\Theta(s^2)\), which supplies that branch's outer lower.

## Single-block affine simplex

Take the uniform standard simplex barycentric variables \(z_0,\ldots,z_d\), and let \(X_1=z_1\), \(X_i=z_1+t(z_i-z_0)\) for \(i\ge2\). For \(0<t<1\), every high is exactly one at \(e_1\). The affine determinant is \(d t^{d-1}\): subtract the first row from each later row and take the minor \(t(I+J)\), where \(J\) is the all-ones matrix of size \(d-1\). Conditional on \(z_1\), exchangeability of \(z_0,z_i\) cancels the first-order variation in moments 1–3; the second moment changes by exactly \(t^2\mathbb{E}(z_i-z_0)^2>0\). Thus \(\delta=\Theta(t^2)\). The vertex \(e_2\) has \(X_2-X_1=t\), giving distance \(\Omega(t)\) from the diagonal. This preserves the simplex cap and uses no volume lower bound.
