# Finite-spline obstruction from signs on the true quartic oval
20:00 lane, mathematical proof with exact BigInt replay. This concerns a separator class, not measurable nonuniqueness.

Use the fixed quartic target
\[
  a=3x+y,\qquad b=x-3y,\qquad A=21/2,\qquad
  Q=(A^2-a^2)(A^2-b^2)-100,\qquad
  K=\{|a|,|b|\le A,\ Q\ge0\}.
\]
Its true boundary \(\Gamma\) is the smooth strict convex inner oval. The old normals are \(L_1=x,L_2=y,L_3=2x+y,L_4=-x+2y\). Write \(I_i=L_i(K)\), and define the actual old support envelope \(\Omega=\bigcap_i\{L_i\in I_i\}\), not a fictitious larger necessary domain. All measurable competitors matching the four old profiles lie in \(\Omega\) up to null sets. Any point of \(\Gamma\) except the at most eight old supporting contacts is in the interior of \(\Omega\).

A weak separator here is
\[
  S(x,y)=c\,L(x,y)^m+\sum_{i=1}^4 f_i(L_i(x,y)),\qquad c\ne0,
\]
with \(S\ge0\) on \(K\) and \(S\le0\) on \(\Omega\setminus K\), in the a.e. sense (or the simultaneous negative). A finite piecewise-polynomial ridge has finitely many break levels, with a real polynomial on every intervening open interval; no differentiability or continuity condition is imposed unless stated.

**Theorem.** For \(m=18,20\), and every added projective normal \(L\) distinct from the measured four, no such weak separator exists even with arbitrary finite piecewise-polynomial old ridges, arbitrary real break levels and degrees, and arbitrary real \(c\ne0\). If all the old ridges are \(C^2\) on the interiors of their actual intervals, the same result holds for \(m=16\), and also for \(m=12\) in the angular subfamily whose normalized slope is \([-3/5,-2/5]\) below. This does not rule out an infinite-piece, genuinely nonpolynomial or nonspline score, a dual limit, or even uniqueness without an attained score.

## 1. Local polynomial rigidity
Set
\[
\mathcal D=-2\partial_x^3\partial_y+3\partial_x^2\partial_y^2+2\partial_x\partial_y^3.
\]
It is a product of four constant fibre derivatives, so it kills each old polynomial ridge. For \(L=ux+vy\), \(\mathcal D(L^m)=(m)_4\Pi L^{m-4}\), where \(\Pi=uv(2u+v)(-u+2v)\ne0\). Set \(R_{m,L}\) to be the unique polynomial multiplier with \(\mathcal D(QR_{m,L})=L^{m-4}\). Here is the needed all-degree proof of uniqueness. In shape coordinates the symbol of \(\mathcal D\) is
\[
 -21(\partial_a^4+\partial_b^4)
 -88\partial_a^3\partial_b+426\partial_a^2\partial_b^2+88\partial_a\partial_b^3.
\]
The map \(R_j\mapsto\mathcal D(a^2b^2R_j)\) on degree-\(j\) homogeneous polynomials is the five-diagonal Toeplitz matrix with main diagonal 426 and off-diagonal absolute row sum at most \(2(88+21)=218\), followed on the input side by positive diagonal factors from multiplication by \(a^2b^2\) in the factorial monomial basis \(a^{j-i}b^i/((j-i)!i!)\). Thus the map is invertible for every \(j\), including at the matrix edge. Compare highest degrees in \(\mathcal D(QR)\), then solve downward. No nonzero polynomial \(R\) has \(\mathcal D(QR)=0\), and no polynomial of degree greater than \(m-4\) can map to a pure degree-\((m-4)\) polynomial.

The polynomial \(Q\) is irreducible over \(\mathbb R\). Seen as a polynomial in \(b\) over \(\mathbb R(a)\), it gives \(b^2=A^2-100/(A^2-a^2)\), a rational function with simple poles at \(a=\pm A\) and therefore not a square. The coefficients over \(\mathbb R[a]\) are relatively prime, yielding polynomial irreducibility. If a polynomial vanishes on an open arc of \(\Gamma\), divide it in \(\mathbb R(a)[b]\) by \(Q\). A nonzero linear remainder would express \(b\) rationally on a subarc parameterized by \(a\), contradicting the same nonsquare identity; a nonzero constant remainder cannot vanish for an interval of \(a\). Thus \(Q\) divides the polynomial.

At a point of \(\Gamma\) away from supporting contacts and the finitely many ridge break lines, take a disk contained in one piece and the interior of \(\Omega\). Its local score agrees with a polynomial \(P\). The a.e. sign constraints hold everywhere off \(\Gamma\) in the disk by continuity, hence \(P=0\) on its boundary arc and \(Q\mid P\). Since \(\mathcal D P=c(m)_4\Pi L^{m-4}\), rigidity gives the identical polynomial
\[
 P=c(m)_4\Pi\,Q R_{m,L}.
\]
Thus the polynomial is *the same on every local boundary-crossing cell*, regardless of the number, location or degree of spline pieces elsewhere. If \(R_{m,L}\) has both signs on \(\Gamma\), it has open strict-sign arcs for both. A finite line union and supporting contacts cannot cover either strict-sign arc. For either sign of \(c\Pi\), one such patch contradicts the separator inequality in open subsets arbitrarily near \(\Gamma\).

## 2. Why the \(C^2\) variant reduces to the interior witnesses
For any true breakpoint \(t\in\operatorname{int} I_i\), its fibre intersects the oval transversely at two points. Fix one, and follow \(\Gamma\) through it. On the two sufficiently short adjacent open arcs, all funny simultaneous lines are either transverse crosses or tangencies (a tangent line is not crossed); outside their common point there are no other intersections of the finite collection. Even if this common point is an old supporting contact, both arcs have generic subarcs in the interior of \(\Omega\). The local polynomial score is the identical polynomial above on both arcs. The difference of these two polynomial identities therefore has form \(\sum_{j\in J} d_j(L_j)=0\), where \(J\subseteq\{1,2,3,4\}\) consists of the crossed ridges and each \(d_j\) is the polynomial difference across its breakpoint (with its appropriate sign). For every homogeneous degree \(k\ge3\), the at most four powers \(L_j^k\) are linearly independent: use a change of chart avoiding a vertical form, then the first \(|J|\) coefficients are a Vandermonde matrix after rescaling. Therefore \(\deg d_j\le2\) individually. Since \(f_j\) is \(C^2\) at the crossed level, the value and first two derivatives of \(d_j\) vanish there, yielding \(d_j=0\). This eliminates every interior breakpoint; a break at an endpoint of \(I_j\) is immaterial a.e. Consequently \(S=c(m)_4\Pi QR_{m,L}\) on the interior of the actual support envelope, and opposite signs of \(R\) at two interior points of \(K\) suffice for contradiction. No external portion of a strip or envelope is used.

## 3. Exact certificates and scope
A quarter-turn preserves \(K\), the old menu, and \(\mathcal D\). Scaling a normal only changes a nonzero constant. Thus take \(L=x+s y\), \(|s|\le1\), omitting old \(s=0,1/2\). The companion self-contained JS replay `finite-spline-boundary-obstruction-replay.js` computes rational homogeneous coefficients of \(R\) recurrently from \(\mathcal D QR=L^{m-4}\); the top right side contains binomial coefficients and lower right sides are zero. All final sign decisions use exact BigInt rational arithmetic.

For boundary locations, use integer shape rays \([p:q]\) with \(\max(|p|,q)=9\), \(-9\le p\le9\), \(0\le q\le9\). For each ray, let \(w\) be the unique first positive root of \((A^2-p^2 w)(A^2-q^2 w)=100\) on \([0,A^2/\max(p^2,q^2)]\); endpoint signs are strict and the product is strictly decreasing there. This gives the real true oval point \((x,y)=\sqrt w(3p+q,p-3q)/10\). The replay isolates \(w\) via 42 exact bisection steps. A homogeneous term of degree \(j\), necessarily even, contributes a polynomial in \(s\) multiplied by \(w^{j/2}\). Its Bernstein coefficients on \([-1,1]\) are enclosed using the radial bracket and monotonicity of \(w^{j/2}\). Interval endpoints evolve by exact positive de Casteljau averaging under slope bisection. On each listed leaf, all lower Bernstein coefficients at the plus-ray are positive and all upper Bernstein coefficients at the minus-ray are negative.

| Degree | Slope interval | Positive shape ray for \(R\) | Negative shape ray for \(R\) |
|---|---|---|---|
| 18 | [-1,0] | (-9,8) | (-9,2) |
| 18 | [0,1/4] | (-9,5) | (-9,0) |
| 18 | [1/4,1/2] | (-9,3) | (9,1) |
| 18 | [1/2,1] | (-9,0) | (7,9) |
| 20 | [-1,0] | (-2,9) | (-9,4) |
| 20 | [0,1] | (-9,0) | (3,9) |

Native node/depth counters: \(m=18\) is 7/3, \(m=20\) is 3/1. Independent of their boundary checks, the replay finds strictly internal physical-coordinate witnesses for \(m=16\): on \([-1,0]\), positive \((-4,2)\) versus negative \((-2,-2)\); on \([0,1]\), positive \((-4,2)\) versus negative \((-2,0)\). For \(m=12\) and \([-3/5,-2/5]\), positive \((1,1)\) versus negative \((0,0)\). Strict true-oval membership is checked by exact integer inequalities in each case.

This is a **nonexistence statement for finite piecewise-polynomial exact sign certificates**, not a claim that a raw moment fails to determine \(K\), that there is any exact measurable impostor, or that Gardner Problem 2.8 is decided. The previous global-polynomial obstruction is strictly weaker at degrees 18 and 20. A continuous or measurable non-polynomial ridge family and the zero-limit/actual-competitor tests are still available. Not Lean-compiled.
