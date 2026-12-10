# Degree six (degree five off the regular affine class) for affine-reflection central hexagons

This strengthens the [companion Degree Eight proof](https://github.com/Sodelin/Research-Commons/blob/c8e4b4c5c3b0b0b8a5fd0cde640d2e4a56d80366/research/2026-12-10-proofbridge-no-D-obstructions-and-lattice-boundary/Affine-Reflection-Hexagons.md) and does not require the earlier general hexagon degree-nine theorem. Same reference and competitors: \(P(a)=\operatorname{conv}((1,0),(0,1),(-a,a),(-1,0),(0,-1),(a,-a))\), \(a>1/2\), any invertible affine image; unrestricted nearby strict hexagons and any projected ties; original normals \(S=((1,0),(0,1),(2,1),(-1,2))\). Through degree six always gives local pairwise Lipschitz; through degree five suffices at every \(a\ne1\). Degree six is necessary at \(a=1\) even with all angles, because affine images of distinct small rotations of a regular hexagon have identical complete mixed moments through five. (For regular hexagons, monomials \(z^j\bar z^k\) with \(j+k<6\) and \(j\ne k\) integrate to zero by rotation through \(\pi/3\); the remaining monomials are rotationally invariant. \(P(1)\) is an affine image of the regular hexagon as consecutive regular unit vertices satisfy \(p_2=p_1-p_0\).)

Use the companion proof's exact boundary moment formula, central reflection parity split, and local full-rank-to-Lipschitz argument. The two parity components are independent for moments at a centered reference. Translate and pull any affine map back to the displayed \(P(a)\); the four measured angular directions remain projectively equivalent to S. Their cyclic sorted cross-ratio convention \([A,B,C,D]=(\det(A,C)\det(B,D))/(\det(B,C)\det(A,D))\) gives 5 or 5/4. All competitors and tangent velocities remain unrestricted; parity is used at the reference only.

## Odd parity through degree five

Opposite velocities are equal. Four directions make the homogeneous degree-one and degree-three derivatives vanish identically, leaving only the two exceptional parameters in the companion proof's determinant, \(q=2a^2-a-2=0\) or \(r=20a^3-11a-2=0\). Each then has a specified rank-one velocity kernel. Its homogeneous quintic has no root at infinity and five distinct real roots. Exact enclosing slope intervals, with integer numerators over 1000, are:
- \(q\): \([-1000,-1000],[245,246],[751,753],[1329,1331],[4072,4074]\).
- \(r\): \([-2817,-2814],[-356,-354],[339,341],[1000,1000],[2943,2946]\).

The replay confirms the exact roots on the two singleton intervals and strict endpoint sign changes on the others, bounding the algebraic parameter in rational intervals. Interval arithmetic shows all ten possible sorted four-subset cross ratios lie strictly between 3/2 and 3. Neither Gardner ratio can occur. Hence the odd velocity is zero using degree five, even at both exceptional parameters.

## Even parity, \(a\ne1\): degree four

Opposite velocities are negatives. In coordinates \(u=(h_{0x},h_{0y},h_{1x},h_{1y},h_{2x},h_{2y})\), the reflection \(x\leftrightarrow y\) splits this six-dimensional space into
\(H_+(u,v,w)=(u,v,v,u,w,-w)\) and \(H_-(u,v,w)=(u,v,-v,-u,w,w)\).
A kernel for the four measured rays forces complete degree-zero and degree-two polynomials to vanish (distinct normals and degree at most two). For \(H_+\) the three rows d0, [U²]d2, [UV]d2 have determinant \(4(a-1)(2a+1)/9\). Thus \(H_+\) is zero for \(a\ne1\). On \(H_-\), the degree-zero and degree-two condition imposes only the nonzero [U²]d2 row. The nullspace has ordered basis \((-(a+1)(2a-1)/D,1,0),((2a-1)(2a+1)/D,0,1)\), where \(D=2a^2+3a+2\). On this basis the [U⁴] and [U³V] rows of d4 have determinant \(4(a-1)(a+1)(2a-1)(2a+1)^2/(225D)\). These identities follow directly from the exact edge formula and are replayed.

The quartic of the remaining anti-invariant mode is \((U^2-V^2)\) times a symmetric real quadratic. If nonzero and with four distinct projective roots, the root quartet is harmonic: it consists of fixed reflection slopes \(+1,-1\) and a pair exchanged by \(z\mapsto1/z\), including 0 and infinity as appropriate. The map \(z\mapsto(z-1)/(z+1)\) sends the quartet to \(\{0,\infty,s,-s\}\), of cyclic cross ratio 2, not 5 or 5/4. Thus measured vanishing forces the quartic identically zero and its two coefficient rows kill the remaining velocity.

## Even parity, \(a=1\): degree six

The remaining kernel after complete d0,d2 is three-dimensional: one invariant mode and two anti-invariant modes. Their quartics span the pencil
\[
 x(4U^4+25U^3V-66U^2V^2+25UV^3+4V^4)
 - y (U^2-V^2)(4U^2-19UV+4V^2).
\]
For a quartic \(A U^4+B U^3V+C U^2V^2+D UV^3+E V^4\), set \(I=12AE-3BD+C^2\), \(J=72ACE+9BCD-27AD^2-27B^2E-2C^3\). The ratio \(J^2/I^3\) where \(I\ne0\) is projectively invariant and unaffected by multiplying the quartic by a nonzero scalar. Indeed swapping the variables preserves both I,J, independent variable scaling multiplies them by the fourth and sixth powers of the determinant, and the shear \(U\mapsto U+tV\) preserves each by expansion (replayed); these operations generate GL2.

For the displayed pencil, \(I=891(3x^2+y^2)\), \(J=-7290x(x-y)(x+y)\), so every nonzero member has \(J^2/I^3<1\): use \(x^2(x^2-y^2)^2\le(3x^2+y^2)^3\) and \(7290^2<891^3\). The Gardner quartet's quartic is proportional to \(UV(U-2V)(2U+V)\), with \((I,J)=(21,162)\) and ratio >1. Therefore the measured quartic cannot vanish at that quartet unless it vanishes identically.

The remaining even velocity is proportional to \((1,-2,2,-1,1,1)\) on the first three vertices (and opposite negatives on the last three). Its degree-six polynomial is \((3/14)UV(U-2V)(U-V)(U+V)(2U-V)\). The six slopes in cyclic order can be written \(-1,0,1/2,1,2,\infty\); their 15 ordered four-subsets give cyclic cross ratios exactly \(\{4/3,3/2,2,3,4\}\) in one cyclic labeling (the other labeling maps \(\lambda\) to \(\lambda/(\lambda-1)\), preserving the set). This excludes the two Gardner ratios and forces the last mode to vanish.

All proof ingredients are algebraic or elementary geometry, with exact finite checks in the extended companion Python/SymPy source. The separate Lean file checks finite arithmetic only, not this theorem. The degree-four obstruction and the exact cubic witness error from the companion proof still hold at both exceptional q/r points, so degree five is also the exact Lipschitz threshold there (although not every nonregular reference need require five).

## Exact local Lipschitz cutoff at every reference in the family

Away from a=1 and the two strict roots of the exceptional determinant factors, the odd block is already killed by d1,d3 and the even block by d0,d2,d4, so degree four suffices. It is necessary at any strict hexagon reference: data through degree three have at most 1+2+3+4=10 independent moment rows but 12 vertex velocity coordinates. Perturb by any nonzero null velocity; the data error is O(t²) while the exposed-support difference from the reference is at least c|t|. At the two exceptional roots degree five is necessary by the companion proof's degree-four null witnesses and sufficient by this note. At a=1 degree six is necessary by the affine regular rotations and sufficient by this note. Thus the exact cutoff for the fixed four rays on the entire displayed family is degree 4 ordinarily, degree 5 at the two exceptional roots, and degree 6 at a=1.
