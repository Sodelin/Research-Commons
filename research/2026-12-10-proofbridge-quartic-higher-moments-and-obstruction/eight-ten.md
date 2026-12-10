# Raw eighth and tenth moments always repair; a twelfth-degree polynomial separator can fail

For the analytic quartic target \(K_0\) and the four fixed exact Gardner X-rays from gardner-quartic-first-four-fail-any-fifth-moment.md, **any** added normal distinct from the four old ones determines \(K_0\) by its single raw eighth moment, and also by its single raw tenth moment. The result holds against every measurable competitor, with the same sign-sector extremum as at orders four and six. In contrast, for the specific new normal \(L=x-y/2\), at order twelve there is **no** nonzero sign-separating polynomial of total degree at most twelve constructed as a sum of old univariate polynomials and a scalar multiple of \(L^{12}\). The latter is a failure of this certificate class, not by itself a measurable counterexample or a proof that a raw twelfth moment cannot work.

## Finite exact recurrence

Let \(Q=Q_4+Q_2+Q_0\) be the quartic score in physical \((x,y)\):
\[
 Q_4=9x^4-48x^3y+46x^2y^2+48xy^3+9y^4,\quad
 Q_2=-(2205/2)(x^2+y^2),\quad Q_0=192881/16.
\]
Let \(D=-2\partial_x^3\partial_y+3\partial_x^2\partial_y^2+2\partial_x\partial_y^3\) be the product of the old four fibre derivatives. It annihilates every old univariate polynomial, and on homogeneous degree \(m\ge4\) has kernel exactly the span of the four old \(m\)-th powers. Indeed its image has full dimension \(m-3\), since \(m-3\) distinct nonold linear powers map to independent \((m-4)\)-th powers, and the old four powers are independent. Its exact action on a new power is
\[
 D(L^m)=m(m-1)(m-2)(m-3)\,\Pi(u,v)\,L^{m-4},\quad
 \Pi(u,v)=uv(2u+v)(-u+2v).
\]
These facts were used already for the hand sixth-moment proof.

For even \(m\), put \(j=m-4\) and seek an even multiplier \(R=\sum_{k=0,2,\dots,j} R_k\) with \(D(QR)=L^j\). For each homogeneous degree \(k\) form the square rational matrix \(T_k:R_k\mapsto D(Q_4R_k)\) in ordinary monomials. The supplied exact replay performs Gaussian elimination, requiring every pivot to exist for \(k=0,2,4,6,8\). Solve downwards:
\[
 T_j R_j=L^j,\qquad T_k R_k=-D(Q_2R_{k+2}+Q_0R_{k+4})\quad(k=j-2,j-4,\dots,0),
\]
where absent components are zero. This proves the exact differential identity and uniqueness of its even polynomial solution under the degree bound. All output coefficients are homogeneous degree \(j\) in \(u,v\), with exact rational coefficients.

## Certified positivity for orders eight and ten

The quartic and \(D\) are invariant under simultaneous quarter-turn of the physical coordinates; the latter follows from the quarter-turn invariance of the homogeneous symbol \(\Pi\). By uniqueness of the recurrence, rotation of the normal is transported to the multiplier. Since \(j\) is even, positive rescaling also preserves positivity. It therefore suffices to take \(L=x+s y\) with \(-1\le s\le1\). Any old-profile competitor is supported in the axial enclosure \(D_{\rm geom}=[-21/5,21/5]^2\) in physical coordinates, since the target is inside the original box \(|a|,|b|<21/2\).

For \(j=4,6\) the resulting finite \(R(s,x,y)\) is strictly positive on the entire box \([-1,1]\times[-21/5,21/5]^2\). The certificate is exact rational tensor Bernstein subdivision, not sampling: convert each axis from monomials on its prescribed interval to a Bernstein expansion on \([0,1]\). For a monomial of degree \(p\), its coefficient at index \(i\) in Bernstein degree \(n\) after mapping \(z=L+(H-L)t\) is
\[
 \sum_{k\le \min(i,p)} {i\choose k}{p\choose k}{n\choose k}^{-1}L^{p-k}(H-L)^k .
\]
The tensor basis consists of nonnegative functions summing to one, so strictly positive coefficients certify strictly positive values throughout the box. The replay clears denominators by one positive factor and, if necessary, splits on successive midplanes by the de Casteljau average rule. Both full-box certificates have exactly 11 visited nodes and depth 3. The degree-eight multiplier also has a separately checked stronger positivity of each homogeneous piece on all its projective charts.

As \(R>0\), \(QR\) is a strict sign separator wherever \(Q\) was. The differential-kernel identities show that \(QR\) is a sum of old ridge polynomials and \(1/[m(m-1)(m-2)(m-3)\Pi]\) times \(L^m\). Lower homogeneous terms of degrees below four are automatically old-measurable. Exact integration on the axial enclosure proves the desired recovery and strict one-sided moment extremum. This does not require support constraints additional to the exact old profiles.

## Exact failure of the low-degree polynomial certificate at order twelve

For \(L=x-y/2\), the recurrence with \(j=8\) has the strictly **negative** value
\[
 R(0,0)= -58840702419147392312925613539961/7562424757908625785349849043435520
\]
and strictly **positive**
\[
 R(1,1)= 60439454296700907612060868394499789768388074794839276339663/
 2409810273128392471904984114101546955435320078395000532500480.
\]
Both points are strictly inside \(K_0\), where \(Q>0\).

Suppose there were a nonzero polynomial of total degree at most twelve with weak separating signs on \(D_{\rm geom}\), from old univariate polynomials and one scalar multiple of \(L^{12}\). Average it with its central reflection. The result is even and still nonzero: the two values at a centrally symmetric pair have the same weak sign, and an analytic polynomial vanishing throughout the open interior would be identically zero. It vanishes all along the true oval. The polynomial \(Q\) is irreducible and divides any polynomial vanishing on its oval, by the rational nonsquare/division argument in [oval division](oval-division.md). Therefore the even separator is \(Q\widetilde R\) with even \(\deg\widetilde R\le8\), and \(D(Q\widetilde R)\) is a scalar multiple of \(L^8\). With zero scalar invertibility of all recurrence matrices forces the zero polynomial. Otherwise \(\widetilde R\) is a nonzero scalar multiple of the displayed recurrence solution, and hence has opposite signs at the two interior points. Neither sign of scalar gives a separator, contradiction. This degree-bounded argument is strengthened to arbitrary old polynomial degrees in the [all-degree recognizer](all-degree-obstruction.md); it does not rule out nonpolynomial old ridges or other uniqueness mechanisms.

## Replay and attribution

The standalone exact source is [check-eight-ten.js](check-eight-ten.js). Hosted V8 executed the rational matrix solves, box and homogeneous Bernstein subdivisions, and both contradictory twelfth-order point signs; the same exact source now also passed native Node. No Lean run, no proof for every higher even order, and no universal resolution of Gardner 2.8 is claimed. The base target, fixed comparison witness and sign mechanism are those explicitly attributed in the earlier quartic and sixth-moment packets.
