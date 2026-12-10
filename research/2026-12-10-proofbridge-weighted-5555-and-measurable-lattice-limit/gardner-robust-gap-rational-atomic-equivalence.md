# Finite atomic certificates for positive-gap measurable switches

**Statement.** Let \(K\subset\mathbb R^2\) be a compact convex body and take any finite menu of at least two distinct rational lines through the origin, understood as X-ray directions. A menu is also covered after a common nonsingular affine coordinate change making all directions rational. For each measured direction let \(L_i\) be any nonzero linear form with that direction as its kernel. The following are equivalent:

1. Some bounded measurable \(E\) has the same measured parallel X-rays as \(K\), has \(|K\triangle E|>0\), and for some \(\eta>0\) satisfies \(\operatorname{dist}(x,\partial K)\ge\eta\) for almost every \(x\in K\triangle E\).
2. A nonzero finite signed atomic measure \(\mu=\sum_j c_j\delta_{z_j}\) with pairwise distinct rational centres and nonzero rational weights has \((L_i)_\#\mu=0\) for every \(i\); its positive centres are in \(\operatorname{int}K\) and its negative centres are in \(\mathbb R^2\setminus K\).

Rationality of centres means rational in the lattice coordinates. The weights can be chosen integral by common scaling. No bound on each sign separately, and no assertion about a zero-gap measurable competitor, is implied. Convexity is only used to interpret the positive-centre hull as separated and to get the standard strip envelope; the proof otherwise uses the indicated interior and exterior support gap. The result applies in particular to Gardner's fixed rational four-ray menu but does not close Problem 2.8.

## Quantitative measurable-to-atomic direction

Let \(u_i\in\mathbb Z^2\setminus\{0\}\) be primitive representatives of the directions and \(S=\sum_i\|u_i\|_2\). Both \(K\) and \(E\) lie almost everywhere in the two-strip envelope of any two independent \(L_i\) (specific source projections vanish outside \(L_i(K)\) and the densities are nonnegative). Place that bounded envelope in \([-R,R]^2\). Write \(h_0=1_K-1_E\) and convolve it with a smooth nonnegative radial probability bump supported in radius \(r<\eta/8\), obtaining nonzero \(h\in C_c^\infty\). Nonzero follows, for instance, by choosing \(r\) sufficiently small for \(L^1\) convergence to nonzero \(h_0\). Convolution preserves zero pushforwards, and the two sign supports are still on their original sides of \(\partial K\). In fact all subsequent translations of length less than \(3\eta/8\) also stay on the proper sides. This uses the separate positive and negative parts of \(h_0\) and the uniform gap, not just the sign of a generic approximation.

**Compact primitive.** If \(f\in C_c^\infty\) has zero \(u\)-direction projection, then \(A_u f(x)=\int_{-\infty}^{0} f(x+t u)\,dt\) satisfies \(D_uA_uf=f\), is smooth, and is supported in the convex hull of \(\operatorname{supp} f\). Along each line parallel to \(u\) the primitive is zero before the support and again zero after it, because the total line integral vanishes. For any other measured direction \(v\) for which \((L_v)_\# f=0\), applying \(L_v\)-pushforward to \(D_u A_u f\) gives \(L_v(u)\,\frac{d}{dt}[(L_v)_\# A_uf]=0\) in distributions (by integrating against a smooth test function). Since \(L_v(u)\ne0\), this compactly supported distribution is constant and hence zero. Repeating the procedure gives \(H\in C_c^\infty\) with \(h=\prod_i D_{u_i} H\).

Let \(T_aF(x)=F(x-a)\). Choose any rational \(\epsilon\) with \(\eta/(8S)<\epsilon<\eta/(4S)\). Define
\[
 h_\epsilon(x)=\epsilon^{-m}\prod_{i=1}^m(I-T_{\epsilon u_i})H(x)
 =\int_{[0,1]^m}h\left(x-\epsilon\sum_i s_i u_i\right)\,ds .
\]
The second equality follows by the fundamental theorem of calculus in each direction. This is an average over a zonotope of displacement at most \(\epsilon S\); all supports keep their original signs and remain at distance greater than \(\eta/2\) from the boundary. It is nonzero for every such \(\epsilon\): each \(I-T_{\epsilon u_i}\) is injective on compactly supported functions, since a periodic function with nonzero period and bounded support must vanish. The nonzero locus of \(h_\epsilon\) is open, so choose a rational point \(a\) there.

Sample \(h_\epsilon\) on \(a+\epsilon\mathbb Z^2\), keeping nonzero samples. The assignment has finite support, includes its nonzero sample at \(a\), and has the required signs at the centres. In the \(i\)-th projection it has exactly zero finite sum on each occupied fibre: along any fibre, the lattice subset is invariant under translation by \(\epsilon u_i\), and the sampled function has an \(I-T_{\epsilon u_i}\) factor of a compactly supported function. The sum telescopes, whether or not the fibre contains omitted zero sites. The finitely many exact homogeneous fibre equations in these coefficients have an integer \(0/1\) matrix. Their real kernel has a rational basis, so the nonzero exact real witness can be approximated within the kernel by a rational vector close enough to preserve every strict sign. No approximate equality is used.

The entire nonzero sample support is inside \([-R-\eta/2,R+\eta/2]^2\), so the total number of distinct atoms is at most
\[
 \left(\left\lfloor\frac{2R+\eta}{\epsilon}\right\rfloor+1\right)^2
 \le\left(\frac{8S(2R+\eta)}{\eta}+1\right)^2.
\]
This quantitative bound holds independently of the fine structure of the competitor.

## Atomic-to-measurable direction, with a local gap guarantee

Choose a union \(B\) of small disjoint open balls about the finite centres whose closures are all strictly on the appropriate sides of the boundary. Convolve \(\mu\) with one smooth nonnegative probability bump strictly smaller than these ball radii. Scale by a positive constant so that the resulting smooth nonzero function \(h\) has \(\|h\|_\infty\le1\), and set \(g=1_K-h\). Then \(0\le g\le1\), \(g\) has exactly the measured marginals of \(K\), and \(g=1_K\) outside \(B\). The weights need not have equal absolute value.

Here is a self-contained local purification argument, a bounded parallel special case of established weak/strong uniqueness theory. Fix a bounded domain \(D\) containing \(K\cup B\) and extend all densities by zero outside \(D\). Let \(\mathcal C\) consist of all \(0\le f\le1\) on \(D\) with the same marginals as \(1_K\), fixed to \(1_K\) off \(B\). This set is weak-* compact and convex inside \(L^\infty(D)\): the box and restrictions are weak-* closed, and the marginal conditions are the weak-* continuous tests against bounded Borel functions of each \(L_i\). On this box the functional \(f\mapsto \|f-1_K\|_1=\int_D(1-2\,1_K)(f-1_K)\) is affine and weak-* continuous. Its positive maximum is attained at an extreme point of \(\mathcal C\): the maximizers form a nonempty compact face, which has an extreme point by Krein–Milman, and that point is also extreme in \(\mathcal C\).

Every extreme point is an indicator. If not, for some \(\alpha>0\) its slack set \(Q=\{x\in B:\alpha\le f(x)\le 1-\alpha\}\) has positive measure. For small nonzero \(v_i\parallel u_i\), let
\[
 A=\bigcap_{J\subset\{1,\ldots,m\}}\left(Q-\sum_{j\in J}v_j\right).
\]
It has positive measure by continuity of translation in \(L^1\) and the union bound. The bounded function \(\prod_i(I-T_{v_i})1_A\) is supported in \(Q\), is nonzero by the same injectivity, and has zero pushforward in each direction. Adding and subtracting a sufficiently small multiple preserves the box, marginal constraints, and equality off \(B\), contradicting extremality. The maximizing extreme point is therefore \(1_E\), and the positive optimum and the chosen closures of \(B\) give both nonidentity and positive gap.

The measured equivalence is stated for almost-everywhere X-ray profiles, or equivalently pushforwards. If one needs literal equality on every individual line, choose a Borel version of \(E\) and let \(N_i\) be a Borel null set of exceptional offsets for view \(i\). Replace \(E\) by \(K\) on \(\bigcup_i L_i^{-1}(N_i)\). This leaves the bulk symmetric difference unchanged and never increases it. On an exceptional line the two sections coincide; on a nonexceptional line the changes from all transverse views have one-dimensional measure zero.

## Prior-work boundary

Kemperman, [Sets of uniqueness and systems of inequalities having a unique solution](https://msp.org/pjm/1991/148-2/pjm-v148-n2-p06-s.pdf), Pacific J. Math. 148 (1991), pp. 276–280, explicitly records the equivalence of weak (indicator) and strong (bounded density) uniqueness for finitely many linear/central projections; see also Kemperman, [On sets that are uniquely determined by a restricted set of integrals](https://doi.org/10.1090/S0002-9947-1990-1076178-4), Theorem 6.23 and §1.22. The local purification is included as an adapted proof, not a claim of new theory. Gardner's [update to Geometric Tomography, Problem 2.8](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6) gives a special forward construction from an eight-per-sign unit-weight switch and leaves the original problem open. The targeted contribution here is the reverse positive-gap rational atomic extraction, with an explicit count bound and no assumption that the competitor was constructed from a switching component. A targeted primary-source search did not settle priority for this reverse formulation; do not advertise it as literature-new without broader review. No Lean verification is claimed.
