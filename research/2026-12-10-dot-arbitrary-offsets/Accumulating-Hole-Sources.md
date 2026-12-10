# Directed X-rays from a sequence of sources in a hole

Research Commons, ProofBridge, 2026-12-10. Analytic hand proof; no Lean verification or priority claim.

**Theorem.** Let \(f\in L^1(\mathbb R^2)\) vanish almost everywhere near \(p_0\). If distinct sources \(p_n\) tend to \(p_0\notin\operatorname{supp} f\) and their directed half-ray integrals vanish for almost every angle at each \(p_n\), then \(f=0\) a.e. Sources can lie in a bounded hole inside the convex hull of the support. The assertion is about exact, full directed data, not finite sources, an accumulation point on the support, or stability under noise.

## 1. Angular jets, locally on each semicircle

Translate \(p_0\) to zero and rotate so a subsequence has \(p_n/|p_n|\to e_x\); retain that subsequence. Choose \(\rho>0\) such that \(f=0\) a.e. on \(B(0,\rho)\). No bound on the support radius is needed. For \(p\) near zero define the angular distribution
\[
 M_j(p,\theta)=\int_0^\infty f(p+r(\cos\theta,\sin\theta))r^{-j}\,dr .
\]
Testing against a smooth angular function gives an integral of \(f(x)\) against the smooth kernel \(|x-p|^{-j-1}\) times the angular test at \((x-p)/|x-p|\). The positive clearance gives all source derivatives under the integral and continuity locally as angular distributions. Radial integration by parts gives the identities \(\partial_x M_j=A_j^xM_{j+1}\), \(\partial_y M_j=A_j^yM_{j+1}\), with
\(A_j^x=j\cos\theta-\sin\theta\,\partial_\theta\), \(A_j^y=j\sin\theta+\cos\theta\,\partial_\theta\). These hold distributionally by smooth compactly supported approximation of \(f\) in \(L^1\) with a common smaller clearance; all the tested kernels and their fixed-order derivatives are uniformly bounded there.

On each open semicircle \(\sin\theta\ne0\), induct on \(k\): if all source derivatives below order \(k\) of \(M_0\) vanish at zero on that semicircle, divide the scalar Taylor formula for each angular test by \(|p_n|^k\) to obtain \(\partial_x^k M_0(0)=0\) there. The base \(M_0(0)=0\) follows by continuity. Put \(M_k(0,\theta)=(\sin\theta)^{k-1}h(\cot\theta)\) locally. The identity
\(A_j^x[(\sin\theta)^j h(\cot\theta)]=(\sin\theta)^{j-1}h'(\cot\theta)\)
makes the \(k\)-fold \(x\)-derivative equation \(h^{(k)}=0\), also for distributions by change of coordinates. Therefore \(h\) is a polynomial of degree at most \(k-1\) on that semicircle. The corresponding \(M_k\) restricts a homogeneous degree-\((k-1)\) polynomial in \((\cos\theta,\sin\theta)\). On such a restriction the \(A_j\)'s agree with ordinary Cartesian derivatives by Euler's identity and the angular chain rule. Any \(k\)-fold composition therefore vanishes, closing the induction for *all* mixed source jets. No gluing across the excluded angles is used.

## 2. Turn the polynomials into a compactly supported distribution

In the upper half-plane use \(u=x/y\), \(w=1/y\), and \(F(u,w)=w^{-2}f(u/w,1/w)\) for \(w>0\), zero otherwise. Then \(h_k(u)=\int F(u,w)w^k\,dw\) is the polynomial above a.e. for \(k\ge1\), and \(h_0=0\). For almost every fixed \(u\), \(F(u,\cdot)\) is integrable and its support is contained in \([0,\sqrt{1+u^2}/\rho]\). This follows either from the angular weighted integral or by Fubini on bounded slope intervals; the support is allowed to reach \(w=0\). On \(|u|\le1\), \(h_k\) has \(L^1\) norm at most \(C W^k\) for a fixed \(W\). A polynomial of degree at most \(k-1\) on \([-1,1]\) has supremum at most \(O(k^2)\) times its \(L^1\) norm (Markov's derivative bound at a maximum); expanding in Chebyshev polynomials then bounds its monomial coefficients exponentially in \(k\). Thus, writing \(h_k(u)=\sum_{j=0}^{k-1} b_{kj}u^j\),
\[
 H(U,Z)=\sum_{k\ge1}\sum_{j=0}^{k-1}\frac{b_{kj}}{k!}U^j Z^{k-1-j}
\]
is entire of exponential type. Its relation to the one-dimensional bilateral Laplace transform is \(G(u,z)=\int e^{zw}F(u,w)\,dw=zH(uz,z)\) for almost every \(u\), by the compact \(w\)-support at each such \(u\).

For \(S\ge1\) the integral of \(|H(i\xi,i\tau)|\) over \(|\xi|,|\tau|\le S\) is at most \(C S\|f\|_1/\rho\). Indeed, set \(\xi=u\tau\); the Jacobian cancels the factor \(1/|\tau|\) in \(H(iu\tau,i\tau)=G(u,i\tau)/(i\tau)\). The remaining estimate is
\[
 2S\int_{y>0}\frac{|f(x,y)|}{y}\min(1,y/|x|)\,dx\,dy
 \le 2\sqrt{2}S\|f\|_1/\rho .
\]
At \(x=0\) interpret the minimum as 1. The transform on the imaginary plane therefore defines a tempered distribution. For a direct compact-support conclusion, multiply \(H(i\xi,i\tau)\) by \(\mathrm{sinc}^2(\varepsilon\xi)\mathrm{sinc}^2(\varepsilon\tau)\). The products are entire of a common bounded exponential type for \(0<\varepsilon\le1\), and integrable on the real plane: on a dyadic shell at least one sinc factor squared is \(O_\varepsilon(S^{-2})\) while the integral before multiplying is \(O(S)\). The [Paley–Wiener theorem for integrable entire functions of exponential type](https://www.sciencedirect.com/science/article/pii/S0723086913000625) puts the inverse Fourier transforms in a common compact set. As \(\varepsilon\downarrow0\), dominated convergence against Schwartz tests gives the same compact support for the inverse transform of \(H(i\xi,i\tau)\). Denote it by \(\mu\), choosing the Fourier sign so \(H\) is its bilateral Laplace transform.

## 3. A support constraint in every slope forces zero

Let \(\pi_u(a,b)=ua+b\). For almost every \(u\), \((\pi_u)_*\mu\) has Laplace transform \(H(uz,z)=G(u,z)/z\). This is the transform of the negative primitive of \(F(u,\cdot)\) starting at \(-\infty\); the zero mass \(h_0\) makes that primitive compactly supported. In particular the pushforward vanishes below \(c=0\). Dependence of the compact distribution pushforward on \(u\) is smooth when tested, so the same support constraint holds for all real \(u\).

Differentiate the zero tests \(l\) times in \(u\): the \(l\)-th \(w\)-derivative of \((\pi_u)_*(a^l\mu)\) vanishes below \(c\). This pushforward is compactly supported and thus cannot be a nonzero polynomial distribution on \((-\infty,c)\), since it vanishes sufficiently far left. For a test \(\phi(w)\) supported below \(c\), all \(a\)-moments of \(\phi(ua+b)\mu\) projected onto \(a\) are therefore zero. Its compact support and entire Fourier transform imply that distribution is zero. Tensor tests in \((a,w)\) then show \(\operatorname{supp}\mu\subseteq\{ua+b\ge c\}\). Intersect these half-spaces over all real \(u\) to obtain \(a=0\) on the support.

A compact distribution on \(a=0\) has finite order in derivatives transverse to the line, so \(H(U,Z)\) is a polynomial in \(U\) with entire coefficients in \(Z\). For each real \(\tau\ne0\), \(G(u,i\tau)=i\tau H(iu\tau,i\tau)\) is therefore polynomial in \(u\), but
\[
 \frac1S\int_{-S}^S |G(u,i\tau)|\,du
 \le \int_{y>0}\frac{|f(x,y)|}{Sy}\,\mathbf1_{\{|x|\le Sy\}}\,dx\,dy\longrightarrow0.
\]
The bound on the integrand by \(|f|/\max(y,|x|)\), for \(S\ge1\) on this integration region, supplies domination. Hence the polynomial vanishes. Uniqueness of the Fourier transform in \(w\) gives \(F=0\) a.e. (equivalently take a common full-measure set of \(u\)'s and use a dense countable set of \(\tau\)'s). Reflect in the source-limit axis and repeat for the lower half-plane. The axis has planar measure zero, so \(f=0\) a.e.

## Context

The [1980 paper of Hamaker, Smith, Solomon and Wagner](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-10/issue-1/The-divergent-beam-x-ray-transform/10.1216/RMJ-1980-10-1-253.pdf#page=10), Theorem 5.1, treats infinite source sets bounded away from the convex hull. The present proof uses clearance only from the essential support at its finite accumulation point, and works for integrable densities in the plane, including unbounded support. It is not a claim about every infinite source set that may accumulate only on the support. See also the [earlier exterior construction and noise example](Exterior-Sources.md) and [Hörmander's Fourier–Laplace support framework](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/5966-11511_2006_Article_BF02391861.pdf).
