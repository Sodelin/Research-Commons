# The unrestricted regular pentagon radial minimum

The scale-free ratio of centered probability moments \(K(Q)=\mathbb E|Z-\mathbb EZ|^4/(\mathbb E|Z-\mathbb EZ|^2)^2\) is uniquely minimized by the regular pentagon, up to similarity, among all positive-area convex polygons with at most five extreme vertices. No covariance or higher moment tensor isotropy is assumed. Together with the [companion hand proof for N≥6](radial-N6-plus.md), this closes the unrestricted radial minimum for every \(N\ge5\). The pentagon proof uses two exact rational interval certificates; it is not a fully formalized Lean proof.

Consequently for every \(N\ge5\), centroid plus polar second and fourth probability moments identify the regular rotation orbit with no area measurement. Three equally spaced actual projection normals recover the centered radial summaries by summing their second and fourth moments, and any two of the normal means recover the centroid. For matching a fixed reference, take moments about its known center; exact matching of means puts both bodies at that center. Raw fourth moments alone do not algebraically recenter a changing origin. Two separately chosen independent degree-\(N\) phases then resolve orientation on the orbit (the base rays alone do not automatically supply an independent phase pair).

## 1. Normalize and reduce to a compact radial range

Center and choose units in which \(2\mu=1\), \(\mu=\mathbb E|Z|^2\). Write \(R=\rho(\theta)\), \(S=R^2\), with angular averages denoted by \(\mathbb E_\theta\). Then
\[
\mathbb E_\theta S^2=\mathbb E_\theta S=A/\pi\le1,\qquad
\frac34K-1=\frac{\mathbb E_\theta[S(S-1)^2]}{\mathbb E_\theta S},
\qquad \mathbb E_\theta[R^3\cos\theta]=0
\]
about any axis. The companion unrestricted \(N\ge6\) proof also shows these facts for the pentagon comparison:

* With \(K\) at most, or sufficiently close to, \(K_5\), the minimum squared inradius \(s_0=\min S\) is strictly greater than \(1/3\). That proof uses the marginal kurtosis bound \(27/16\) when \(s_0\le1/10\), and a one-sector cap contrast at least \(1/54>9/500\) for \(s_0\in[1/10,1/3]\).
* Each support distance is at most two thirds its marginal support width, and that width is at most \(\sqrt{24}\) times that marginal standard deviation by the triangular tent model. Since each variance is at most \(\mu=1/2\), every radius is at most \((2/3)\sqrt{12}<231/100\).

The standard regular formula with \(c=\cos(2\pi/5)>(77/250)\) gives \(K_5<509/375\). In particular \((3/4)K_5-1<9/500\).

## 2. Two folded integral certificates, with no covariance terms

Orient angle zero along a closest support normal. If the support distance is at most \(h\), then \(R\cos\theta\le h\) wherever \(\cos\theta>0\). Each of the following polynomials subtracts only multiples of radial scale and centroid identities:
\[
P_1(r,c)=r^2(r^2-1)^2-\frac{15}{100}r^2(r^2-1)-\frac{21}{100}c r^3,
\]
\[
P_2(r,c)=(r^2-1)^2-\frac{108}{1000}r^2(r^2-1)-\frac{178}{1000}c r^3.
\]
Thus their angular averages are respectively \(\mathbb E_\theta[S(S-1)^2]\), and \(\mathbb E_\theta[(S-1)^2]\), no matter the covariance.

For \(P_1\), take \(h=163/200\), \(R\in[577/1000,231/100]\). For \(P_2\), take \(h=33/40\), \(R\in[163/200,231/100]\). In each case the stand-alone exact Python replay bounds the angular average below by
\[
(2/\pi)(29/1000)>(7/11)(29/1000).
\]
It folds \(0\le\theta\le\pi\) into the two cosine signs of \(t=\tan(\theta/2)\in[0,1]\) as in the companion scalar-covariance proof, using rational \(c(t)=(1-t^2)/(1+t^2)\), midpoint-symmetric pointwise minima, and the weight \(1/(1+t^2)\). The front cap retains all radial bins with lower endpoint at most \(h/c_\text{lo}\). Within each angular bin the only angular term is the cubic, rounded down at the appropriate rational cosine endpoint. On each radial bin the polynomial lower bound is the minimum of its seven exact degree-six Bernstein coefficients, with common positive integer denominator \(100000\cdot60\cdot1000^6\). The outer integral uses the correct-sided weight endpoint depending on the sign. The code asserts all strict rational constants used below. The inequality \(\pi<22/7\) also follows directly by integrating \(x^4(1-x)^4/(1+x^2)\) over \([0,1]\), whose positive value is \(22/7-\pi\).

The \(P_1\) result implies that \(h\le163/200\) is impossible when \(K\le K_5\), or even for sufficiently small departures above: \(\mathbb E S\le1\) and the lower bound is larger than \(9/500\). Therefore \(s_0>(163/200)^2>83/125\).

For \(P_2\), let \(\gamma=G_5/(2\pi)\), where \(G_5=15\sin(2\pi/5)/(2+\cos(2\pi/5))\). Then \(\gamma\le1\) since \(g(\theta)=3\sin\theta/(2+\cos\theta)\) is strictly concave and \(g(0)=0,g'(0)=1\). Also \(\gamma>\gamma_0=(7/44)\cdot15(95105/100000)/(2+30902/100000)>491/500\), by the rational sine/cosine bounds checked in replay. Define \(D=1-I_0/I\ge0\) from the same-area regular pentagon's quadratic minimum. Then
\[
\mathbb E_\theta[(S-1)^2]=1-\mathbb E_\theta S
  =1-\gamma(1-D).
\]
If \(D\le1/1000\), this is at most \(1-\gamma_0(999/1000)\), strictly below the \(P_2\) certificate. Hence if the closest support is at most \(33/40\), then \(D>1/1000\).

## 3. Pay for a possible missing clipping disk

Set \(u=K_5/2+1/4000\) in the normalized units and \(b=2u\). Define \(f(r)=r^4-2ur^2\) and make it constant for \(r\le\sqrt u\) to obtain nondecreasing \(f_{\rm clip}\). Fejes Tóth's comparison for \(f_{\rm clip}\) at fixed area and at most five sides gives \(\int_Q f_{\rm clip}\ge\int_{P_A}f_{\rm clip}\), where \(P_A\) is the centered same-area regular pentagon. On the disk, \(f-f_{\rm clip}=(u-r^2)^2\ge0\); outside it the difference is zero. Even without assuming \(P_A\) contains that disk, its correction is at most the *full* disk correction, giving
\[
J-2uI\ge J_0-2uI_0-B,\qquad
B=\int_{\{|z|^2<u\}\setminus Q}(u-|z|^2)^2\,dz
=\frac{\pi}{3}\mathbb E_\theta (u-S)_+^3.
\]
Thus
\[
K-K_5\ge 2(b-K_5)D+K_5D^2-\frac4{3\mathbb E S}\mathbb E_\theta (u-S)_+^3.
\]
Primary comparison reference: [Gruber, equations (3),(7)](https://www.dmg.tuwien.ac.at/gruber/gruber_arbeiten/short1.pdf).

If the clipping disk is not contained, then the closest support is below \(\sqrt u<33/40\), so \(D>1/1000\). Since \(S>83/125\), \(u-83/125<3/200\), and \(1-u>8/25\), the correction is at most
\[
C\,\mathbb E_\theta[(1-S)^2]\le C(9/500+D),\qquad
C=\frac{4}{3(83/125)}\frac{(3/200)^3}{(8/25)^2}.
\]
Here the first bound uses \((1-S)^2\ge(1-u)^2\) on \(S\le u\); the second uses \(1-\gamma(1-D)\le9/500+D\). The function \(D^2/(9/500+D)\) is strictly increasing for \(D\ge0\). The exact integer/rational comparison \( (4/3)\cdot10^{-6}>C(9/500+1/1000)\), together with \(K_5>4/3\), shows that the quadratic gain exceeds the missing-disk penalty for all \(D\ge1/1000\). In fact the difference has a uniform positive margin. This contradicts \(K\le K_5\) and also rules out all sufficiently small positive residuals from \(K_5\) in the missing disk case.

Consequently the disk is contained, the penalty is zero, and \(K-K_5\ge D/1000+K_5D^2\). At equality \(D=0\), so the quadratic polygon moment lemma identifies the regular pentagon. The same explicit fan-deficit identity as for \(N\ge6\) gives global \(O(\sqrt\delta)\) orbit robustness when centroid, normalized polar second and normalized polar fourth residuals are \(O(\delta)\). No sign condition on the cubic tensor or on covariance anisotropy was used.

The [exact rational replay](verify-radial-pentagon.py) checks both polar interval covers and the rational final margins.
