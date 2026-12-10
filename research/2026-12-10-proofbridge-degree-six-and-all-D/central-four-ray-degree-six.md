# Universal degree six for four fixed rays at strict centrally symmetric hexagons

## Claim

For every strictly convex centrally symmetric reference hexagon \(K_0\), the actual directional moments through degree six along Gardner's four fixed normal lines
\[
 (1,0),(0,1),(2,1),(-1,2)
\]
give a pairwise local Lipschitz inverse in Hausdorff distance on unrestricted nearby strict hexagons. The competitors need not be centrally symmetric. No projected ties or vertex anchoring assumptions are imposed. Degree six is necessary for a statement valid at every such reference, even if all angular directions are measured, by the affine-regular rotational examples. This is a local theorem, not a global injectivity theorem for the truncated data.

The new part is a **universal even-tangent degree-six theorem for every non-reflective strictly central hexagon and any four distinct projective normals**. Combining that with the earlier audited reflective even result and the all-central four-ray odd degree-five result gives the stated Gardner theorem. There is no reliance on the general strict-hexagon degree-nine theorem.

## 1. Reduction and the generating-function identity

Translate the reference center to zero. At a central reference the tangent reflection is \((Jh)_i=-h_{i+3}\); it multiplies the directional moment derivative of degree \(d\) by \((-1)^d\). Thus the even tangent means \(h_{i+3}=-h_i\) and is determined by even rows alone; the odd tangent means \(h_{i+3}=h_i\). Work first only on the even tangent.

Use an invertible linear coordinate change and cyclic relabeling (again allowing a reversal when choosing coordinates) to put the reference vertices at
\[
(1,0),(0,1),(-a,b),(-1,0),(0,-1),(a,-b).
\]
Its three opposite-pair turns, up to a common positive factor, are \(p=a+b-1,\ q=a-b+1,\ r=1-a+b\). Strictness gives \(p,q,r>0\), and the cycle labels and reversal induce every permutation of these three turns. If they are distinct, arrange \(p>q>r\). Then \(a=(p+q)/(q+r)>b=(p+r)/(q+r)>1\). Affine change replaces measured normals by another projectively equivalent quartet. Let \(S=a+b+1\) denote the area in the normalized reference.

For any centered central hexagon with three successive vertex projection levels \(X,Y,Z\), set \(u_1=X^2,u_2=Y^2,u_3=Z^2\), \(e_j=e_j(u_1,u_2,u_3)\), and \(f_k=\binom{2k+2}{2}\mu_{2k}\) for the actual directional moments \(\mu_d\). Direct fan integration gives
\[
 \sum_{k\ge0} f_k s^k=\frac{S+B s}{1-e_1s+e_2s^2-e_3s^3}
\]
with a direction-dependent \(B\) (and the corresponding area \(S\) in each polygon). To see this, write the three successive vertex vectors as \(A_0,A_1,A_2\), and put \(D_1=\det(A_0,A_1)\), \(D_2=\det(A_1,A_2)\), and \(D_3=\det(A_2,-A_0)\). Each opposite pair of fan triangles contributes
\[
 \frac{D_1(1+sXY)}{(1-sX^2)(1-sY^2)},\quad
 \frac{D_2(1+sYZ)}{(1-sY^2)(1-sZ^2)},\quad
 \frac{D_3(1-sXZ)}{(1-sZ^2)(1-sX^2)}
\]
respectively. The quadratic numerator coefficient after combining is \(-XYZ(D_1Z+D_2X-D_3Y)=0\), because the analogous linear identity holds for the three planar vectors. This proof uses actual moments, not projected knot assumptions. It remains valid along an even tangent perturbation because all those perturbed polygons stay central about this fixed origin.

If the moments through degree six vanish to first order on four distinct normal lines, degree zero and the full degree-two homogeneous polynomial vanish to first order; write \(E h=0\) for those four coefficient rows. Thus \(\dot f_0=\dot f_1=0\) identically. Put \(q_0=f_1/S\), \(l_i=q_0-e_1+u_i\). Differentiating the generating recurrence gives
\[
 \dot f_2=S\sum_i l_i\dot u_i,\qquad
 \dot f_3-e_1\dot f_2=S\sum_i u_i l_i\dot u_i.
\]
For example \(f_2=e_1 f_1-e_2 f_0\), \(f_3=e_1 f_2-e_2 f_1+e_3 f_0\), and \(e_2-u_j u_k=u_i(u_j+u_k)\) give these identities directly.

## 2. Factor the degree-four and degree-six forms

Choose angular coordinates \(m,n\) by taking the projective normal vector to be \((X,Y)\) where
\[
 L=m+n,\quad X=(b+1)m+bn,\quad Y=am+(a+1)n,\quad Z=-am+bn.
\]
Then \(Z=-aX+bY\), \(X+Y=SL\), \(X-Z=Sm\), and \(Y+Z=Sn\). This is an invertible angular coordinate change because its determinant is \(S>0\). If \(h=(h_{0x},h_{0y},h_{1x},h_{1y},h_{2x},h_{2y})\) denotes the first three velocities, write \(\delta X=(X,Y)\cdot h_0\), \(\delta Y=(X,Y)\cdot h_1\), \(\delta Z=(X,Y)\cdot h_2\), at fixed angular coordinates of this reference. Define the degree-two forms
\[
 A=r X\,\delta X,\qquad B=q Y\,\delta Y,\qquad C=-p Z\,\delta Z.
\]
At the normalized reference the three identities \(S l_1=r (X+Y)(X-Z)\), \(S l_2=q (X+Y)(Y+Z)\), and \(S l_3=-p(X-Z)(Y+Z)\) follow by expanding the displayed fan formula for \(f_1\). Hence
\[
 \dot f_2=2S^2 F,\quad \dot f_3-e_1\dot f_2=2S^2 G,
 \qquad F=LmA+LnB+mnC,\quad G=X^2LmA+Y^2LnB+Z^2mnC.
\]
The exact replay independently checks both as row identities with the lower derivative rows included before setting \(Eh=0\).

Here is the useful factorization, with a shape-only quadratic \(Q_0\):
\[
\begin{split}
Q_0&=(b+1)^2m^2+2(S-ab)mn+(a+1)^2n^2,\\
G-Q_0 F&=S Lmn D,\\
D&=(2(b-1)m-qn)A+(-rm+2(a-1)n)B+(-rm-qn)C.
\end{split}
\]
Indeed, each of \(X^2-Q_0,Y^2-Q_0,Z^2-Q_0\) is divisible respectively by \(n,m,L\); after dividing, the residual linear forms are the displayed coefficients of \(A,B,C\), each times \(S\).

## 3. No nonzero even tangent: the exact rank and divisibility argument

The following identities use raw area and quadratic coefficients for the four rows \(E\), and coefficient order \(m^3,m^2n,mn^2,n^3\) in \(D\). They are obtained by exact integration along the six edges and expanded symbolically in the attached standalone replay. The first four columns of \(E\) have determinant \(-(a-b)rqS^2/54\). Appending the evaluation of \(F\) at one of the three special angular lines, the first five columns of the augmented matrix have determinants:
\[
\begin{array}{c|c}
 m=0 & -(a-1)(a+1)rq^2S^2/54\\
 n=0 & (b-1)(b+1)r^2qS^2/54\\
 L=0 & (a-b)(a+b)rqpS^2/54.
\end{array}
\]
All are nonzero since \(a>b>1\) and \(p,q,r>0\). The six-row determinant after appending to \(E\) the first two coefficient rows of \(D\) is \((b-1)r^4q^2p^2S^3/27\), also nonzero.

On the two-dimensional kernel of \(E\), the three angular evaluations of \(F\) have the same one-dimensional kernel. Indeed, each has rank one there by the corresponding nonzero minor, and each kills the explicit nonzero vector
\[
 h_*=(a q p,-(b+1)q p,(a+1)r p,-b r p,rq,rq).
\]
The replay verifies \(Eh_*=0\) and
\[
 F(h_*)=pqrS\,Lmn\,W,\qquad
 W=(2a-b-1)m+(a-2b+1)n.
\]
This is not the zero quartic since \(2a-b-1>0\). Consequently no nonzero \(h\) on \(\ker E\) gives the identically zero quartic, and when \(F\) contains any one of the three special factors it contains all three and \(h\) is a multiple of \(h_*\).

Now suppose a nonzero even velocity is invisible through degree six at four distinct projective normals. \(F\) is nonzero and vanishes at those four lines, so it is a product of their four distinct real linear equations. \(G\) vanishes there as well. Hence \(F\mid G\), equivalently \(F\mid LmnD\).

- If \(F\) has no special factor \(L,m,n\), this divisibility implies \(F\mid D\). Since \(D\) is cubic this gives \(D=0\), and the nonzero six-row determinant of \(E\) plus two \(D\) coefficients forces \(h=0\).
- If \(F\) has a special factor, \(h\propto h_*\), so cancellation of the common \(Lmn\) in \(F\mid LmnD\) forces \(W\mid D(h_*)\). But at the nonzero point \((m,n)=(a-2b+1,-(2a-b-1))\) where \(W=0\), exact evaluation is
\[
 D(h_*)=-3(a-1)(a-b)(b-1)pqrS^3\ne0.
\]
This is a contradiction.

This is a full algebraic argument for the even tangent off reflection, without an angular spacing condition except distinctness. The nonzero-minor checks are symbolic identities, not point samples.

## 4. The universal Gardner result and exact local cutoff criterion

If two turning determinants agree, relabel so \(q=r\), hence \(a=b\). The earlier affine-reflection degree-six proof established the required even detection for the Gardner quartet (degree four already if \(a=b\ne1\), and degree six at the affine-regular \(a=b=1\)). The earlier universal odd tangent certificate gives degree-five detection for the Gardner quartet at every central reference, including non-reflective ones and tied projections. Parity splits the degree-six kernel into these two separately annihilated components, so the full derivative is injective.

The directional moment maps are polynomial in a strict cyclic chart, including when projected levels coincide. A positive least singular value at the reference persists under a small enough derivative variation; integrating the derivative along a segment within a small convex coordinate chart gives a lower Lipschitz bound for the data difference relative to matched coordinate distance. Each nearby strict competitor is cyclically matched by exposing each of the six reference vertices and taking disjoint small neighborhoods. Hausdorff distance is bounded by the maximum matching displacement. This proves the claimed local pairwise statement for arbitrary nearby strict competitors, not merely even or centrally symmetric competitors.

One can now describe the exact cutoff for every central reference with the original four, pointwise:
1. If the even measured degree-four derivative on \(\ker E\) is singular, the cutoff is **6**: odd degree five adds nothing to its nonzero even kernel, whereas degree six is sufficient.
2. Otherwise the cutoff is **5** when the explicit odd determinant invariant of the universal odd-degree-five proof vanishes, and **4** otherwise. Without the invariant vanishing, degree one and three already fix the odd component; with it, the nonzero odd kernel survives all degree-four data, even with extra angular directions.
Degree three cannot suffice for any strict reference because at most \(1+2+3+4=10\) independent polynomial angular rows act on twelve vertex coordinates. Any nonzero derivative-kernel velocity destroys local Lipschitz stability: perturb along that velocity to get \(O(t^2)\) data difference but at least \(c|t|\) Hausdorff displacement by a suitable exposing support direction. The symmetric pair of perturbations \(\pm t\) strengthens this to impossibility of inverse Hölder exponent greater than \(1/3\) for the truncated data at the cutoff-minus-one situations just described. In the affine-regular case distinct small rotations have identical complete moments through five, so degree six is necessary even with every direction.

## 5. Reference dependencies and verification

The new standalone source verifies the actual moment derivative identities, factorization, the rank minors, the common special kernel and the strict fourth-root exclusion by exact polynomial arithmetic over the rationals. Its SHA-256 is b1d22dc6de847157f890816a27f4d55fe8a8b3fa33bdd8f56b0caf11d45b4fc0. It requires Python 3 and SymPy only. The executed outputs were:
- PASS actual boundary moment identities and sextic reduction
- PASS rank, common special line, and fourth-root nondivisibility

The other components are the separate all-central odd-five certificate from the 14:30 lane and the even part of the affine-reflection degree-six certificate from the 14:15 lane. This is exact mathematical reasoning supported by finite symbolic checks, not a Lean kernel claim. No projected-knot case table is used in the new even part.
