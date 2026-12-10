# Probability-normalized generic rank: full mixed menus and a sparse sufficient condition

Fix \(N\ge4\). Write \(A(P)\) for polygon area and \(\overline M_{k,n}(P)=M_{k,n}(P)/A(P)\) for the probability-normalized directional moments; the degree-zero row is now constant. This addendum uses the analytic scaffold proof in [the arbitrary-menu rank proof](arbitrary-menu-rank.md).

1. Whenever \(R_m(d)\le2N\) and \(m\ge2\), the normalized degree-\(d\) menu has generic rank \(R_m(d)-1\). The raw menu has row rank \(R_m(d)\); keep one area row and choose the \(R_m(d)-1\) independent homogeneous rows above degree zero. On the positive-area chart the change \((A,M)\mapsto(A,M/A)\) of the target is a diffeomorphism, so dropping \(A\) gives the claim.
2. Whenever \(m\ge4\) and \(R_b(d)\ge2N\) for \(b=\min(m-1,d)\), the normalized degree-\(d\) menu has generic rank \(2N\). In particular, if \(m\ge d+1\), its generic rank is exactly \(\min(2N,\binom{d+2}{2}-1)\) for every \(d\). At any menu with enough distinct fixed normals through that degree, the normalized generic local threshold is therefore the least \(d\) with \(\binom{d+2}{2}-1\ge2N\). Local and strict-reference assumptions are the same as in the raw theorem. No claim is made for all few-direction normalized menus; the stated sufficient condition can leave a gap.

## Volume-column test for full normalized rank

For any polynomial test space let \(M(P)\) be its unnormalized vector. If the augmented matrix \([D_{\!P}M,\ M(P)]\) has rank \(2N+1\), normalization loses no vertex rank. Indeed \(D_{\!P}(M/A)[h]=0\) is equivalent to \(D_{\!P}M[h]=(D_{\!P}A[h]/A)M(P)\), and column independence forces \(h=0\).

Use the abstract polygon scaffold of the raw tile proof for \(b\) mixed directions at degree \(d\), or at its smaller raw threshold degree. This is admissible with \(b\ge3\), since \(R_b(d)\ge2N\ge8\) already forces \(d\ge3\). That construction has an injective abstract height derivative on exactly \(N\) cells and uses at most \(b\) original scaffold sides. It lies in \(\mathcal P_{d,b}\subseteq\mathcal P_{d,m}\). If there are \(s\le b\) scaffold lines \(\ell_i\), the extra polynomial
\[
F(x,y)=\prod_{i=1}^{s}(y-\ell_i(x))
\]
belongs to \(\mathcal P_{d,m}\), since \(s\le d\) and \(s\le m-1\). It vanishes on the entire scaffold boundary, so its abstract first-variation row is zero for every cell variable. But its value has a strict constant sign in the interior: each factor is a signed support-line distance up to a positive constant. Thus \(M_F(P)=\int_P F\,dA\ne0\), certifying the extra volume column.

The augmented rank persists on making the polygon strict: both the abstract height test coefficients and the bulk integrals vary continuously, and the strict trace parametrization identifies the actual vertex Jacobian. It then persists in the small coalescence limit-to-actual step for an arbitrary fixed ray menu because the divided-difference transforms are linear in the moment values as well as their derivatives and converge in both. Undoing affine transport does not change rank. The resulting normalized moments are rational on the positive-area chart, so a single witness gives the claimed generic rank. Lower counts, local exact fibers and local Hausdorff Lipschitz statements again follow from dimension, the submersion theorem, and the inverse function theorem.

When \(m\ge d+1\) and the normalized row count can reach \(2N\), take \(b=d\); then \(R_d(d)=\binom{d+2}{2}-1\). Otherwise item 1 applies. For example, every far-enough fixed angular menu has exact generic local threshold \(d=3\) for quadrilaterals, \(d=4\) for \(5\le N\le7\), and \(d=5\) for \(8\le N\le10\).

Related primary work: Kohn, Shapiro and Sturmfels, [*Moment varieties of measures on polytopes*](https://journals.sns.it/index.php/annaliscienze/article/view/918), in particular Section 6 studies generic dimensions and global algebraic fibers of selected probability-normalized quadrilateral moments. Here the conclusion is local generic rank and not a count of global fibers, with no priority claim. Analytic proof, not Lean-compiled.
