# The nonclassical degree-six angle obstruction is exactly one algebraic interval

Let \(\lambda\ge2\) denote the larger cyclic cross ratio of four distinct real projective normal lines. There are explicit algebraic endpoints \(L_*,H_*\), described below, such that degree-six directional moments give a pairwise local Hausdorff Lipschitz inverse at **every** strict centrally symmetric reference, with unrestricted nearby strict hexagonal competitors, exactly for
\[
 \lambda\notin \{2,3,4\}\ \cup\ [L_*,H_*].
\]
Here the angular obstruction set for this universal local guarantee includes its endpoints. The interval is nonempty, as bounded by the certified comparisons below. No claim that a particular observed data stream is exactly ambiguous for \(\lambda\) in this additional interval is made; its lower statement is instability of the degree-six inverse.

## Exact implicit endpoints

With the normalized positive turns \(p\ge q\ge r\) and \(p+q+r=1\), let \(w_0<w_1\) be the unique roots in \((0,1/27)\) of \(2w^2-29w+1\) and \(4w^3-560w^2-3575w+125\), respectively. For each \(w\in[w_0,w_1]\), let \(p,q,r\) be the ordered positive roots of
\[
 x^3-x^2+\frac{45w+2w^2}{5-6w}x-w=0,
 \qquad a=(p+q)/(q+r),\quad b=(p+r)/(q+r).
\]
For this normalized central hexagon use the signed cofactors of row zero of the odd degree-one/three boundary moment matrix as the nonzero odd null velocity; form its directional homogeneous quintic \(B_5\). Its five distinct finite angular roots in the chart \(U=1-z/2,V=z\) are ordered increasingly. For each \(j=0,1,2,3,4\), delete root \(j\) and let \(R_j(w)\) be the larger cyclic cross ratio of the remaining four. Define
\[
 L_*=\min_{\substack{w_0\le w\le w_1\\0\le j\le4}} R_j(w),
 \qquad
 H_*=\max_{\substack{w_0\le w\le w_1\\0\le j\le4}} R_j(w).
\]
These optimization definitions are exact but not asserted to be minimal-polynomial isolations. The proved numerical inequalities are
\[
 5/2<L_*<2.5923<2.6392<H_*<8/3 .
\]

## Why this describes the entire additional obstruction set

Any strict central shape on the odd determinant-zero locus can be sorted into the displayed chart by relabeling the three turn classes. Its normalized product \(w=s_3\) lies in \((0,1/27)\); the upper endpoint equality \(w=1/27\) is the affine regular shape and is not singular for these odd rows. The singular relation forces the displayed \(s_2\). The discriminant
\[
 \frac{4w(2w^2-29w+1)(4w^3-560w^2-3575w+125)}{(6w-5)^3}
\]
would be strictly negative outside \([w_0,w_1]\) in that interval, which is impossible for the three real positive turn values. Conversely throughout \([w_0,w_1]\) the three roots are real and positive, as shown in the earlier continuum-obstruction proof. Thus this is the whole sorted strict singular locus, not only an arc inside it.

The all-central odd interval certificate gives rank five and five simple finite angular quintic roots along the whole closed arc. Hence each \(R_j(w)\) is continuous, and each branch image is a compact real interval. The earlier certified endpoint inequalities show the images of branches 0 and 1 overlap and their union contains \([2.5923,2.6392]\). The extended exact endpoint check further shows that the right-endpoint ratios of branches 2, 3, and 4 each lie strictly inside this rational subinterval. Consequently **all five branch images have connected union**, namely the single closed interval \([L_*,H_*]\). The strict outer bounds \(5/2,8/3\) come from the separate stronger safe-flank interval replay; the strict inner comparisons come from the two overlapping endpoint branches.

The endpoints are algebraic: the turn coordinates and each quintic root are algebraic functions of \(w\) over \(\mathbb Q(w)\), and simple real roots vary analytically on the open arc. Each larger-ratio branch is an analytic algebraic function there because the two cyclic ratios do not meet at 2 (the safe-flank replay excludes 2 everywhere on the arc). If a branch is constant, its value is algebraic. Otherwise it satisfies an irreducible polynomial \(P(w,y)\) over \(\mathbb Q\) depending on \(w\). At an interior extremum, differentiating gives \(P_w=0\); \(P\) and \(P_w\) have no common factor, so such critical values are algebraic by elimination. Endpoint values are algebraic by the exact endpoint construction. Minima and maxima over the five branches are therefore algebraic.

Off \(D=0\) the odd tangent is already killed by complete degrees one and three. On \(D=0\), its one-dimensional kernel survives the measured odd degree-five rows exactly when the measured quartet is projectively equivalent to one of these five four-root subsets, that is, when its larger cyclic ratio belongs to their union. Degree six adds only an even row and cannot kill this odd mode. The companion symmetric-perturbation argument yields \(O(t^3)\) moment differences against \(\Omega(t)\) Hausdorff differences, so no pairwise inverse Hölder exponent \(>1/3\) exists at some strict central reference for each such menu.

The separately proved even classification kills all even tangents through degree six exactly for the universal menu condition \(\lambda\notin\{2,3,4\}\). The excluded classical menus admit exact full-profile central ambiguities at an affine regular reference. Combining these facts and the local strict-chart argument gives the stated exact menu classification.

**Exact replay.** The companion source extends the existing rational endpoint checks by verifying the three omitted right-endpoint ratios lie in \((2.5923,2.6392)\), hence verifying overlap of all five continuous images. It requires Python 3 + SymPy only and prints PASS all five continuous quartet images overlap. The complete-arc and finite-root claims still use the existing exact odd determinant/rank/interval certificate; no Lean claim.
