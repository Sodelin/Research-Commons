# Degree three plus two degree-five phases for reflection-symmetric pentagon competitors

Fix a regular pentagon \(P\). Take its complete probability-normalized mixed moments through degree three, plus two actual directional degree-five scalars with normal angles \(\alpha_1,\alpha_2\) satisfying \(\sin(5(\alpha_2-\alpha_1))\ne0\). This identifies \(P\) globally among **reflection-symmetric convex pentagons and all convex polygons with fewer than five vertices**. The target has pairwise local Lipschitz inverse among all strict pentagons by its previously proved local rank nine at degree three and the added phase rank. This note does **not** exclude remote nonsymmetric pentagon aliases.

## Exact reflection-symmetric cubic classification

Up to an invertible affine map and choosing which way the axis points, any strictly convex reflection-symmetric pentagon has profiles between \(x=\pm w(y)\), with bottom paired vertices at \(y=0\), middle paired vertices at \(y=1\), and one axial tip at \(y=1+h\), \(h>0\). Scale its bottom half-width to 1 and write its middle half-width as \(r>0\). On the first interval \(w=1+(r-1)y\), and on the second \(w(1+ht)=r(1-t)\). This also describes any pentagon admitting an affine reflection after conjugating that reflection to a Euclidean one. There can only be one axial vertex (odd count and at most two extreme vertices on one line); the other axis intersection is the midpoint of the opposite edge.

Let
\[
m_k=\int y^k w(y)\,dy,\qquad n_k=\int y^k w(y)^3\,dy .
\]
Reflection kills the centered cubic terms odd in \(x\). The remaining two cubic conditions are
\[
m_0^2m_3-3m_0m_1m_2+2m_1^3=0,\qquad m_0n_1-m_1n_0=0 .
\]
The latter uses \(\mathbb E[X^2\mid Y=y]=w(y)^2/3\). Clearing constant denominators yields the polynomials \(C(h,r)\), \(D(h,r)\) in the companion exact replay. The resultant eliminating \(r\) is
\[
-2160h(h-1)^2(h+1)^{15}(h^2+h-1)
\big(5h^6+15h^5+223h^4+921h^3+1509h^2+1112h+320\big).
\]
All coefficients in the last factor are positive, so \(h>0\) requires \(h=1\) or \(h^2+h-1=0\). The \(h=1\) specialized cubics have gcd 1 (the formal resultant vanishes there because leading coefficients drop). At the positive root of \(h^2+h-1=0\), the penultimate subresultant reduced modulo that equation is
\[
2\big[(53284h+86217)r-(86217h+139501)\big].
\]
This must vanish for any common root; its leading coefficient is positive and it gives \(r=1+h\), using \(h^2=1-h\). Substituting this value makes both equations zero. These are exactly the shape ratios of the regular pentagon in this affine chart: \(\sin(2\pi/5)/\sin(\pi/5)=1+h\) for the two widths and \((1-\cos(2\pi/5))/(\cos(2\pi/5)+\cos(\pi/5))=h\) for the two heights. Thus reflection-symmetric strict pentagons with zero centered cubic tensor are affinely regular.

## Consequences for two phases

The measured centroid fixes the center; isotropic covariance of a regular reference makes an affine-regular pentagon candidate genuinely regular, with the same radius by its covariance. On that orbit the degree-five phases recover angle modulo \(2\pi/5\), since the centered degree-five directional moment is \(R^5\cos(5(\theta-\alpha))/336\) and \(\sin(5(\alpha_2-\alpha_1))\ne0\). A quadrilateral with zero centered cubic is a parallelogram because in affine diagonal coordinates \((-a,0),(0,-1),(b,0),(0,t)\) the normalized marginal centered third moment is \((b-a)(2a+b)(a+2b)/270\); the other coordinate gives the same midpoint condition for its diagonal. With the same covariance it is a scaled square, and every degree-five directional moment is zero by central symmetry. The two independent regular phases cannot both be zero. A positive-area triangle has nonzero centered cubic tensor in some affine coordinate, so is excluded already by the baseline. These observations prove the scoped global claim. The phase amplitude follows by fan triangulation: on each center-to-consecutive-vertices triangle the normalized pure complex fifth moment is the fifth power of its first vertex times \(2/(6\cdot7)\), because the relevant geometric sum of six consecutive fifth-root powers is one. The two conjugate pure terms are the only terms in the directional expansion surviving the fivefold rotation.

Exact polynomial integration, resultant, and specialized root checks are executable in the companion SymPy replay. The conclusion does not promote the numerical general-pentagon probes to a proof. No formal Lean claim.

The [exact symbolic replay](verify-reflective-pentagon.py) checks the polynomial and resultant identities; it is not a script for checking arbitrary nonsymmetric competitors.
