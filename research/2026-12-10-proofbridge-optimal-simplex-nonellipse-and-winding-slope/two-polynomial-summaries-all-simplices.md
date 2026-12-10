# The optimal two polynomial summaries for every capped simplex

For every oriented nondegenerate \(d\)-simplex \(P\), \(d\ge2\), there are **two calibrated polynomial linear expectation summaries** that identify it globally among all positive-volume \(d\)-simplices: one mean coordinate and one polynomial expectation. They give a global-small-residual pointwise \(O(\sqrt\delta)\) Hausdorff estimate, sharp for this menu, without a volume floor. The count two is optimal against even arbitrary one continuous linear expectation. This resolves the previously open higher-dimensional simplex case in the capped class, not the no-cap case. It is a mixed polynomial aggregation result, not a two-ray measurement assertion.

## 1. Coordinate calibration and moments

Write \(n=d+1\), \(D_j=n(n+1)\cdots(n+j-1)\), and use uniform barycentrics \(U=(U_1,\ldots,U_n)\) for a competitor simplex. Prescribe the reference first-coordinate vertex levels to be any distinct real numbers \(a_i^*\) summing to zero (for example \(i-(n+1)/2\)). The first summary is \(\mathbb E X=0\), so for every exact candidate \(X=a\cdot U\) obeys \(\sum_i a_i=0\). Put \(h_j=h_j(a)\) for their complete homogeneous symmetric polynomials and \(h_j^*=h_j(a^*)\). The identity
\[
\mathbb E X^j=\frac{j!}{D_j}h_j
\]
implements every \(h_j\) as a known linear moment expectation.

We use the remaining \(n-2\) coordinates \(Y_k\), \(k=2,\ldots,n-1\), to regress \(X^k\) on the barycentrics. Their Gram matrix is \(W=(I+\mathbf1\mathbf1^\top)/D_2\). The covector \(v^{(k)}_i=\mathbb E U_i X^k\) and least-squares coefficient \(b^{*(k)}\) are
\[
v^{(k)}_i=\frac{k!}{D_{k+1}}q_k(a_i),\qquad
q_k(x)=\sum_{j=0}^k x^j h_{k-j},\qquad
b^{*(k)}=W^{-1}v^{(k)}.
\]
The first formula follows by differentiating the \((k+1)\)-st simplex moment in \(a_i\), and \(\partial_{a_i}h_{k+1}=q_k(a_i)\) from the generating product. Since \(q_k\) is monic degree \(k\), the reference coefficient vectors \(b^{*(k)}(a^*)\) together with the constant and \(a^*\) are an invertible Vandermonde change of basis. Thus prescribing the reference \(Y_k\) levels to equal these vectors indeed defines an invertible affine chart on any target simplex.

## 2. The regression identity yields squares of successive moments

Define \(C_k=D_2(k!/D_{k+1})^2\) and \(A_k=(k-1)(n+k)/(n+1)>0\) for \(k\ge2\). The residual \(R_k=\min_b\mathbb E[(b\cdot U)-X^k]^2\) obeys
\[
R_k=\left(\frac{(2k)!}{D_{2k}}-2k C_k\right)h_{2k}
   +C_k A_k h_k^2
   -2C_k\sum_{j=2}^{k-1}(k-j)h_j h_{2k-j}.                 \tag{1}
\]
Here \(h_1=0\). To verify it, write \(H(t)=\sum h_jt^j=\prod(1-a_it)^{-1}\). Then \(\sum_i q_k(a_i)=(n+k)h_k\). Also
\[
\sum_i\frac{H(t)H(u)}{(1-a_it)(1-a_iu)}
=nH(t)H(u)+\frac{t^2H'(t)H(u)-u^2H'(u)H(t)}{t-u}.
\]
The diagonal coefficient \([t^ku^k]\) is
\[
(n+k)h_k^2+2\sum_{j=0}^{k-1}(k-j)h_{2k-j}h_j.
\]
Indeed the antisymmetric quotient contributes \(k h_k^2\) and for each \(j<k\) the pair of swapped monomials contributes \(2(k-j)h_jh_{2k-j}\). Substituting in \(R_k=\mathbb EX^{2k}-v^\top W^{-1}v\) with \(W^{-1}=D_2(I-\mathbf1\mathbf1^\top/(n+1))\) proves (1).

Subtract the linear \(h_{2k}\) coefficient in (1), and subtract the reference value and affine tangent of the remaining quadratic expression in the displayed \(h\)'s. These are all linear combinations of actual moment rows plus fixed constants. Write \(e_j=h_j-h_j^*\). The corrected residual is exactly
\[
T_k=C_k A_k e_k^2
 -2C_k\sum_{j=2}^{k-1}(k-j)e_j e_{2k-j}.                 \tag{2}
\]
For an actual \(Y_k=b^{(k)}\cdot U\), the corresponding corrected polynomial expectation is \(T_k+(b^{(k)}-b^{*(k)})^\top W(b^{(k)}-b^{*(k)})\). Hence every \(T_k\) is realized by a linear summary with an additional nonnegative regression square. This hierarchical structure is the essential mechanism: every cross product has at least one earlier index \(j<k\).

## 3. The last moment and compact-region coercivity

The coefficients of \(D(t)=\prod_i(1-a_it)\), of degree at most \(n\), are polynomial in \(h_2,\ldots,h_n\) by the triangular reciprocal recurrence. Every higher \(h_j\) is thus polynomial in those \(n-1\) coordinates, and \(h_{2n}\) is quadratic in \(h_n\) with leading coefficient one, when the other coordinates are held fixed. Indeed write \(D=D_0+d_n t^n\), with \(D_0(0)=1\), and take degree \(2n\) in
\[
D^{-1}=D_0^{-1}-d_nt^nD_0^{-2}+d_n^2t^{2n}D_0^{-3}+\cdots .
\]
Also \(h_n=-d_n+\) a polynomial of earlier moments. Subtract the reference value and affine tangent in \((h_2,\ldots,h_n)\) from \(h_{2n}\) to get a linear-moment term \(T_n\).

Fix a radius \(R_0>\max(1,|a_i^*|)\). On the compact \(\max_i|a_i|\le R_0\), polynomial expansions and Cauchy give
\[
T_n\ge \tfrac12 e_n^2-C\sum_{j<n}e_j^2 .
\]
For example expand the quadratic in \(h_n\) about \(h_n^*\): cross terms have bounded coefficients times \(|e_n|\sum_{j<n}|e_j|\), and the earlier-only Taylor remainder is bounded by their squared norm. Also all \(h_{2k-j}\) in (2) are Lipschitz in the complete \(h_2,\ldots,h_n\) vector on a fixed enclosing box. Choose positive weights \(\lambda_k\) in descending order \(n-1,n-2,\ldots,2\). At stage \(k\), add \(\lambda_k T_k\) large enough to make the current coefficient of \(e_k^2\) positive. Every new cross term is bounded by \(\lambda_k C\sum_{j<k}|e_j|\sum_{l=2}^n|e_l|\); absorb those involving \(l\ge k\) into at most half their already-positive coefficients by Young's inequality, adding only finite negative squared coefficients for earlier \(j<k\). Products entirely among earlier indices cost only earlier squares. After the last stage,
\[
F_0(a):=T_n+\sum_{k=2}^{n-1}\lambda_k T_k\ \ge\ c\sum_{j=2}^n e_j^2
\quad\hbox{on }\max_i|a_i|\le R_0.                       \tag{3}
\]
In the vertex level variables \(a_i\), \(F_0\) is a fixed polynomial of degree at most \(2n\); thus \(|F_0(a)|\le C(1+R^{2n})\) with \(R=\max|a_i|\). No global positivity of \(F_0\) outside the chosen compact set is presumed.

## 4. A high even barrier, linear in moments

For large \(L>n\), let \(T_{\mathrm{high}}(a)\) be \(h_{2L}\) minus its reference value and affine tangent in \((h_2,\ldots,h_n)\). Add \(K R_0^{-2L}T_{\mathrm{high}}\), with fixed finite \(K\) chosen below. There is a uniform lower bound
\[
h_{2L}(a)\ge c_n R^{2L}\qquad(L\ge1).
\]
Indeed if \(|a_i|=R\), then \(U_i\ge1-1/(4L)\) has probability \((4L)^{-(n-1)}\), and on that event \(|X|\ge R(1-1/(2L))\). Bernoulli gives \((1-1/(2L))^L\ge1/2\), and squaring gives the (2L)-power lower bound (1/4); multiply by \(\binom{n+2L-1}{n-1}\ge (2L)^{n-1}/(n-1)!\) to get the claimed constant. Choose \(K c_n> 3C R_0^{2n}+1\) after fixing \(F_0\). Then, for \(R\ge R_0\) and \(L>n\), the unsubtracted positive barrier dominates the possible negative \(F_0\), with uniform room of order \(1+R^{2n}\).

The subtracted reference value and tangent coefficients divided by \(R_0^{2L}\) decay exponentially up to polynomial factors of \(L\). In fact near \(h^*=(h_2^*,\ldots,h_n^*)\), the \(n\) distinct real roots are smooth functions of the moment coordinates, lying in \((-R_1,R_1)\) for some \(R_1<R_0\). The monomial representation of \(h_{2L}\) involves only \(\binom{2L+n-1}{n-1}\) monomials, with first and second root-coordinate derivatives bounded by a polynomial in \(L\) times \(R_1^{2L}\) up to fixed constants. Chain rule gives the same local estimate for moment-coordinate derivatives. Thus after scaling the tangent subtractions have uniformly tiny coefficients (and grow at most \(O(1+R^n)\) outside), preserving the outside dominance for large \(L\). Near \(h^*\) the entire corrected barrier is bounded by an arbitrarily small constant times \(\sum e_j^2\) by Taylor, preserving (3). On the rest of the compact region \(R\le R_0\), (3) gives a fixed positive gap, and the only possibly negative part of the barrier is its tiny affine subtraction, since \(h_{2L}\ge0\) everywhere. Increase \(L\) to preserve this gap too.

## 5. Final menu and noisy bound

Take the second summary to be the polynomial expectation realizing \(T_n+\sum_k\lambda_k T_k+K R_0^{-2L}T_{\mathrm{high}}\), with each \(T_k\), \(k<n\), realized using its actual \(Y_k\) regression square and linear corrections as in section 2. The remaining terms are all explicitly linear functions of \(X\) moments. The score is globally nonnegative once the first row has centered \(X\), and zero requires \(e_2=\cdots=e_n=0\) and every regression Gram square zero. The \(h\) vector recovers the monic root polynomial, hence the distinct oriented calibrated \(X\)-level pairing, and the regression coefficients recover each remaining level. This proves exact identification.

The same menu is globally localized under small noisy rows without a volume floor. Its integrand has a positive leading pure \(X^{2L}\) power dominating all lower pure \(X\) corrections plus the positive weighted squares \((Y_k-X^k)^2\). Thus bounded observations bound raw \(\mathbb E|X|^{2L}\), every regression square, and consequently raw second moments of every \(Y_k\). The fixed positive Gram bounds all vertex coordinates. Recentering \(X\) by \(O(\delta)\) costs \(O(\delta)\) in the polynomial expectation on these bounded supports. The positive gaps above imply \(h\) is near \(h^*\); near there the quadratic bound and Gram squares give moment-coordinate and regression errors \(O(\sqrt\delta)\). The simple root chart and polynomial regression formulas give matched vertex errors of the same order. A small translation in any \(Y_k\) direction leaves the first mean row fixed and adds exactly \(\lambda_k t^2\) to the aggregate, showing sharpness and nearby opposite-translation pair aliases.

One expectation alone cannot identify the target: if the continuous integrand is nonconstant on the interior, its average is strictly between two interior point values. Sufficiently small translated congruent simplices at those points straddle the average, and a continuous translation (remaining within the reference if desired) yields an exact smaller-volume alias. If it is constant on the reference, any proper inner simplex already matches. Thus two is optimal in this capped class. The no-cap \(d+1\)-summary lower result is unaffected.
