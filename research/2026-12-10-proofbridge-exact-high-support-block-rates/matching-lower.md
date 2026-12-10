# Matching lower examples for proper branches

For a fixed chosen proper branch with \(2\le m<d\), both constructions below can keep **all** measured high supports exactly one. The first makes the all-low vertex hard to recover; the second makes the outer error at least of square-root order.

## A lower family with all high supports exactly fixed

Assume \(m\ge2\). In the source \(d\)-simplex take \(H=\sum_{\rm rep}x_r\) and remove the low region \(\{H<t\}\). Its normalized mass \(A\) is of order \(t^m\). Indeed \(H\) has density proportional to \(H^{m-1}(1-H)^{d-m}\): the \(m\) visible low coordinates contribute the first power and the discarded \(d-m\) free coordinates contribute the second. Its conditional mean on the low region is \(m t/(m+1)+O(t^2)\). By exchangeability of the representative coordinates, each has conditional mean \(t/(m+1)+O(t^2)\) there.

Put the source remainder through the invertible affine copying perturbation
\[
Z_r=x_r,\quad
Z_j=x_{r(j)}+s\left(x_j-\frac{1-x_{r(j)}}d\right)
\quad(j\text{ nonrepresentative}),\qquad s=t^{m+1}.
\]
This differs uniformly from the exact copying map by \(O(s)\), with determinant \(s^{d-m}\). For \(m=d\) there are no nonrepresentative rows. All the \(Z_j\) have high support exactly one: the block representative vertex survives the cut and attains one, while \(x_j\le1-x_{r(j)}\) ensures \(Z_j\le1\). Finally apply the same high-fixed rescaling in all coordinates, \(W_j=1+(1+A/d)(Z_j-1)\). All high supports remain exactly one, and the competitors have positive volume.

For the exact copied coordinate the full-simplex normalized \(k\)-th moment is \(M_k=k!/\prod_{a=1}^k(d+a)\). Removing the low region changes it by
\[
A M_k+O(A t+A^2)
\]
for \(k=1,2,3\), since on that region every copied coordinate is in \([0,t]\). The perturbation adds \(O(s)\). The first-order change from rescaling about the apex is
\[
(A/d)\,k(M_k-M_{k-1})=-A M_k,
\]
by the displayed cone moments. Hence the residual after all changes is \(O(A t+A^2+s)=O(t^{m+1})\). It is even of exactly that order: for a representative first moment the leftover is \(-A\,t/(m+1)+O(A t^2+A^2)\), with no copying perturbation, by the conditional low mean above; \(A^2=o(t^{m+1})\) for \(m\ge2\).

The sum of the representative coordinates on the resulting competitor is at least \((1+A/d)t-m A/d=t+O(t^m)\). Thus the missing all-low vertex is at distance at least \(c t\), while the bodies approach the desired block. Clipping and the uniformly small affine changes give the other \(O(t)\) distance bound. This proves the obstruction.

For \(m=1\), use the balanced affine copying perturbation alone (no cut and no high rescaling), with parameter \(s\). Its conditional-mean zero correction gives moment residual \(O(s^2)\), all high supports are exactly one, and a nonrepresentative difference coordinate reaches \(s(1-1/d)\) at a source low vertex. The second raw moment in such a row has strictly positive \(s^2\) correction, so the residual has this exact order. This supplies the sharp square-root lower when all high supports are exact.

## A representative-sum excess at exact highs

Assume \(m\ge2\) and choose two distinct representative indices \(i,j\). Use the ordinary source simplex with barycentric coordinates \(\lambda_0,\lambda_1,\ldots,\lambda_d\). For small \(s>0\) map its coordinates into the prescribed branch as follows:
\[
X_i=\lambda_i+s(\lambda_j-\lambda_0),\qquad
X_r=\lambda_r\ \ (r\ne i\text{ representative}),\qquad
X_q=X_{r(q)}+s^2\lambda_q\ \ (q\text{ nonrepresentative}).
\]
The affine map is invertible: subtract the representative row from each nonrepresentative row, making its row \(s^2\lambda_q\); the remaining representative block has determinant \(1+s\), from the coefficient of \(\lambda_i\) in \(X_i\). Thus the full determinant is \((1+s)s^{2(d-m)}>0\). It converges to the desired copying map.

Every \(X_r\) achieves its maximum one at its own representative source vertex, and is strictly less than one at all other vertices (for the modified row, its other values are \(s,-s,0\)). Each nonrepresentative row also achieves one at its block representative vertex, with all other values still below one for small \(s\). Hence all measured high supports equal one exactly.

Conditional on \(\lambda_i\), the other \(d\) barycentric coordinates are exchangeable. Therefore \(s(\lambda_j-\lambda_0)\) has conditional mean zero; its first variation in every measured power of \(X_i\) vanishes, and its second raw moment residual is exactly \(s^2\mathbb E[(\lambda_j-\lambda_0)^2]>0\). Other representative rows are unchanged, and nonrepresentative rows add only a uniformly \(O(s^2)\) perturbation to a representative. Thus the actual residual is \(\Theta(s^2)\).

At the source vertex \(e_j\), the image has representative coordinates \(X_j=1,\ X_i=s\), with the other representatives zero. The representative sum is \(1+s\), while it is at most one anywhere in \(S_\pi\). This gives outer directed distance \(\ge s/\sqrt m\), proving sharpness. For the single block, the previously frozen balanced copying family fixes every high support and attains transverse difference of order \(s\) at residual \(\Theta(s^2)\), which supplies that branch's outer lower.
