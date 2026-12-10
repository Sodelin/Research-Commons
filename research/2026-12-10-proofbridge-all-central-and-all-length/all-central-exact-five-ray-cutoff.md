# Universal exact 4/5/6 cutoff at strict central hexagons with one extra X-ray direction

Keep the original four fixed Gardner normals and add **any** fixed fifth projective normal distinct from them. At every strictly convex centrally symmetric hexagon reference, the exact cutoff of the local pairwise Hausdorff Lipschitz inverse, for unrestricted nearby strict hexagons and actual directional moments, is:
- **6** if the reference is an affine image of a regular hexagon;
- **5** if the following determinant invariant vanishes;
- **4** otherwise.

To compute the determinant invariant, normalize the reference to vertices \((1,0),(0,1),(-a,b),(-1,0),(0,-1),(a,-b)\), let \((p,q,r)=(a+b-1,1+a-b,1-a+b)\), and let \(s_j=e_j(p,q,r)\). The condition is
\[
 40s_1^4s_2-360s_1^3s_3-48s_1s_2s_3-16s_3^2=0.
\]
It is symmetric and homogeneous of degree six, so cycling, reversing, and using a different vertex basis do not affect it. At the affine regular shape \(p=q=r\) it is nonzero. There is no projected-gap or anchor condition. This theorem uses the original four normals as a subset, not five arbitrary normals.

## Sufficiency

Use the exact boundary derivative, affine coordinate conversion, and opposite-vertex parity splitting from the companion universal odd tangent result. That result proves that the odd tangent is detected through degree five by the original four rays, and its \(d=1,3\) coefficient computation already gives degree-three detection when the displayed invariant is nonzero. Thus the additional ray is not needed for the odd part.

For the even tangent, five distinct projective lines interpolate every homogeneous binary form through degree four. Its moment rows of degrees zero, two and four can therefore be considered as complete mixed moment rows. For distinct turn values \(p,q,r\), the six-row minor using degree zero, the three degree-two coefficients, and the two pure \(U^4,V^4\) coefficients of the quartic is
\[
 -\frac{2}{6075}(a-1)(a+1)(a-b)(b-1)(b+1)
 (a-b-1)(a-b+1)(a+b-1)^2(a+b+1)
 (a^2b+ab^2+3ab+a+b+1).
\]
An exact symbolic edge-integration replay verifies this identity. It is nonzero: strictness gives \(a,b>0,\ |a-b|<1<a+b\), while distinct \(p,q,r\) is equivalent to \(a\ne1,b\ne1,a\ne b\).

If exactly two turning determinants are equal, relabel the opposite pairs to arrange \(q=r\) and hence \(a=b\ne1\). In the earlier exact affine-reflection proof, the reflection-even block of the even tangent has complete d0,d2 determinant \(4(a-1)(2a+1)/9\), and the reflection-odd block's remaining two coordinates have independent d4 coefficient rows with determinant \(4(a-1)(a+1)(2a-1)(2a+1)^2/[225(2a^2+3a+2)]\). Thus full even degrees through four detect every nonregular central reference. If all three turn values are equal, the reference is affinely regular, and the earlier affine-reflection result proves degree-six tangent detection with the original four alone. This proves the claimed sufficient degrees. The usual strict vertex-chart differentiability and derivative integration give the stated pairwise local Lipschitz inverse at each reference.

## Necessity

Through degree three there can be at most \(1+2+3+4=10\) independent rows even with all angular directions, versus twelve strict vertex velocity coordinates. In a nonzero tangent null direction the moment error from the reference is \(O(t^2)\), while a support direction exposing a displaced vertex gives Hausdorff distance at least \(c|t|\). Therefore degree four is necessary.

On the displayed determinant-zero locus there is a nonzero opposite-equal velocity annihilating the complete homogeneous derivatives of degrees one and three. All the even derivatives vanish automatically on that parity component. Hence through degree four no local Lipschitz inverse is possible even with complete mixed moments, using the same support argument. The pair of perturbations with velocities \(\pm h\) also has moment difference \(O(|t|^3)\) through degree four, so no pairwise Hölder estimate of exponent \(>1/3\) is possible there, without a demand that the cubic be the first nonzero term.

At an affine-regular reference, nearby distinct small rotations of the regular model, followed by the same fixed affine map, share all complete mixed moments through degree five. For regular hexagons this follows from the \(\pi/3\) symmetry and the complex monomials \(z^j\bar z^k\): if \(j+k<6\), the integral is zero unless \(j=k\), and the latter monomials are rotationally invariant. Thus degree six is necessary even if all directions are supplied.

## Scope and provenance

The new even-minor identity is independently replayed with exact polynomial arithmetic. The needed diagonal even and affine-regular facts are in the [degree-six companion](https://github.com/Sodelin/Research-Commons/blob/c03565fdc9accd827f4b31d33e3380b1d05a1809/research/2026-12-10-proofbridge-sharp-hexagons-BBBD-and-three-extra-band/diagonal-hexagon-cutoff.md). The odd tangent certificate for all central shapes is the separate [universal odd-tangent proof](all-central-odd-five-degree-eight.md) and [exact interval replay](verify-all-central-odd-five.py). The earlier universal degree-nine strict-hexagon theorem is **not** needed for this five-ray exact cutoff. These are local, actual-moment results, not an unrestricted finite-angle tomography statement.
