# Exact projective four-ray menu classification with central hexagon competitors

For four distinct real projective normal lines, let \(\lambda\ge2\) be their larger cyclic cross ratio. The following are equivalent:

1. At every strict centrally symmetric hexagon reference, the actual directional moments through degree six give a local pairwise Hausdorff Lipschitz inverse on nearby **strict centrally symmetric hexagons**.
2. \(\lambda\notin\{2,3,4\}\).

Degree six is necessary for a menu-wise guarantee at every central reference, since at an affine regular reference small distinct rotations of the regular model have equal complete moments through five. For each excluded \(\lambda\), there is exact local full-profile noninjectivity even within the central class, by the earlier regular-reflection-axis construction. This is a local classification on the symmetric competitor class. The broader theorem allowing nonsymmetric nearby competitors still needs the odd tangent and can fail at some other angle ratios, as shown by the separate continuum obstruction.

## Reduction to the even tangent

Work in the strict centrally symmetric coordinate chart \(c+p_i,c-p_i\), where \(c\) is the center and the first three \(p_i\) are consecutive relative vertex positions. Translate the reference to center zero. The first moment is \(\mu_1(n)=\operatorname{area}(P)n\cdot c\), so a moment derivative kernel has zero center velocity. Its remaining velocities at opposite relative vertices are negatives, i.e. the even tangent.

When the three opposite-pair turn determinants are distinct, the preceding universal even degree-six proof works for any four distinct normals. When two are equal but the reference is not affinely regular, reduce to the diagonal shape and apply the earlier reflection-odd quartic argument: its even quartic can only vanish at four distinct measured angles if their quartet is harmonic, which has larger cross ratio 2. In particular even degree four already suffices in this reflective nonregular case for the allowed menus.

## The new affine-regular divisibility calculation

Normalize the affine regular reference to consecutive first-half vertices \((1,0),(0,1),(-1,1)\). Its complete area and quadratic even derivative matrix has rank three on the six even vertex coordinates. A scaled basis of the residual kernel, in first-half vertex coordinate order, is
\[
 h_+=\frac{45}{2}(5/3,-7/3,-7/3,5/3,1,-1),\quad
 h_-=\frac{105}{2}(-2/7,1,-1,2/7,0,0),\quad
 h_{\rm rot}=\frac{14}{3}(1,-2,2,-1,1,1).
\]
The exact boundary moment calculation on this basis gives quartic \((F_+,F_-,0)\) and sextic \((G_+,G_-,H)\), with
\[
\begin{split}
F_+&=4U^4+25U^3V-66U^2V^2+25UV^3+4V^4,\\
F_-&=-(U^2-V^2)(4U^2-19UV+4V^2),\\
G_+&=\frac{45}{7}(U^2-UV+V^2)(U^4+7U^3V-18U^2V^2+7UV^3+V^4),\\
G_-&=-\frac{15}{28}(U^2-V^2)(12U^4-58U^3V+49U^2V^2-58UV^3+12V^4),\\
H&=UV(U-2V)(U-V)(U+V)(2U-V).
\end{split}
\]
All these identities are checked by signed edge integration in the standalone replay.

For residual coordinates \(x,y,z\), the two measured forms are \(F=xF_++yF_-\), \(G=xG_++yG_-+zH\). If \(x=y=0\), the sextic \(H\) has six distinct projective roots with slopes \(-1,0,1/2,1,2,\infty\), whose four-subsets have larger cyclic ratios exactly \(2,3,4\). Thus a pure rotation cannot be a kernel for an allowed menu.

If \(F\ne0\), simultaneous vanishing at four distinct normals requires \(F\mid G\). Suppose \(x\ne0\), set \(t=y/x\), and dehomogenize at \(U=1,V=w\). The quartic has leading coefficient \(4(t+1)\). For \(t\ne-1\), take the remainders of \(G_++tG_-\) and \(H\) modulo this quartic. Divisibility of their linear combination requires these two remainders to be linearly dependent. Their determinant on rows \(w^2,w^3\) is the exact rational function
\[
 \frac{23625(t-1)}{32(t+1)}.
\]
Hence only \(t=1\) is possible in this chart. The remaining possibilities are \(t=-1\) and \(x=0\). All three possibilities satisfy the binary quartic invariant identity
\[
 J(xF_++yF_-)=-7290\,x(x-y)(x+y)=0.
\]
The companion invariant calculation gives \(I=891(3x^2+y^2)>0\) on a nonzero quartic. If it has four distinct real projective roots, \(J=0\) forces its larger cyclic ratio to be 2: moving three roots to \(0,1,\infty\) expresses the squared invariant ratio of the four-root set as \((\lambda-2)^2(\lambda+1)^2(2\lambda-1)^2/(\lambda^2-\lambda+1)^3\). Thus this branch is also impossible for an allowed menu.

The center row and the even argument prove full rank on the central coordinate chart. The usual local integration of the derivative in a small convex chart gives the pairwise Hausdorff Lipschitz inverse. At the excluded ratios, opposite rotations reflected in the axes of the regular hexagon give exact equal profiles, as in the previous angle endpoint result. The four-element cyclic-ratio set of the six axis directions was also verified with exact rational determinants in the current replay.

**Verification.** Python 3 + SymPy only; the standalone source prints PASS actual even moment pencil, divisibility minor, and regular axis ratios. The nonregular pieces depend on the existing universal even-six symbolic proof and the earlier reflective nonregular quartic calculation. No odd interval replay is needed for this central-only classification, and no Lean claim is made.
