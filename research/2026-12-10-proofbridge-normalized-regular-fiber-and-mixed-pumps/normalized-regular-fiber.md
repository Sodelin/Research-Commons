# Exact normalized regular-polygon fiber from a one-sided profile sign bound

## Result

Let \(P\) be a regular \(N\)-gon, \(N\ge3\), with circumradius \(R\), inradius \(\rho=R\cos(\pi/N)\), and center chosen as the origin. Suppose a positive-area convex polygon \(Q\) with at most \(N\) extreme vertices has the same probability-normalized mixed planar moments of all total degrees through \(N-1\). Then \(Q\) is a rotation of \(P\). Conversely the rotations all have these moments. No area measurement is required.

This completely determines the normalized exceptional baseline fiber from the preceding regular calibration work. Combined with its exact one-dimensional tangent kernel and the nonzero pure degree-\(N\) moment, two additional degree-\(N\) directional scalars in distinct phases give global identification at every regular reference and a pairwise local Lipschitz inverse among unrestricted nearby strict \(N\)-gons. One extra continuous scalar cannot both globally isolate an orbit point and be pairwise locally injective there: if its value at that point is unique, the punctured rotation circle is connected and all other scalar values are strictly to one side, making the point a local extremum. This is a scoped exceptional-reference result; it does not prove the unrestricted radial fourth/second ratio conjecture.

## 1. Profile sign bound when the reference has few levels

Consider the normalized chord profile \(f\) of a reference polygon in a unit normal direction. Its support interval is \([a,b]\), its height is positive inside, and it is piecewise affine there, with \(q\) distinct interior knot levels. On an extreme support line that meets just a tip, the one-sided profile limit is zero; if it is a support edge of positive length the one-sided limit is positive. Outside support extend the profile by zero. Let \(h\) be another normalized planar convex-body profile whose support has a nonempty open overlap with \((a,b)\), and put \(g=h-f\).

On each of the \(q+1\) open affine cells of \(f\), positivity of \(g\) is possible only inside the support of \(h\), and there \(h-f\) is concave. Hence it has at most one positive sign block in that cell (ignore isolated zeros and take sign blocks in the almost-everywhere sense). There are at most \(q+1\) positive sign blocks inside \((a,b)\). Let \(k\in\{0,1,2\}\) be the number of tails where \(h\)'s support strictly extends outside \([a,b]\). Each tail adds a positive block unless it merges with an inner positive block. If the reference endpoint has zero one-sided height (is a tip), then any such tail merges: the endpoint is strictly inside the support of \(h\) by overlap and extension, so \(h\) is continuous and positive there, while \(f\) tends to zero. Thus only tails at reference support edges may add blocks. If \(e\) counts these edge tails, there are at most \(q+1+e\) positive blocks. Furthermore \(g\) is positive at each of the \(k\) outermost ends with such a tail. Consequently the number of sign changes satisfies
\[
\operatorname{sc}(g)\le 2(q+1+e)-k. \tag{1}
\]
It is enough to count maximal alternating nonzero sign intervals; the sign-block bound itself is finite and applies even when the competing profile is not piecewise affine, so sign transitions can be counted after discarding zero intervals. The bound remains valid when some projected knots coincide or the competing profile has supporting jumps. A zero difference is treated separately.

If \(g\) is nonzero and has at most \(N-1\) sign changes, a sign-matching polynomial of degree at most \(N-1\), with one root at each transition, gives a nonzero integral against \(g\). Thus such a difference cannot have equal moments through degree \(N-1\). Equality or nonzero of a profile always refers to equality almost everywhere; equal profiles have equal support intervals. In this application both centroids are zero by the first moments, so every projected support has zero in its interior and the required open overlap holds.

## 2. Compare every direction to side-axis and vertex-axis regular profiles

The reference's normalized mixed moments below degree \(N\) are rotation-invariant. Indeed the complex monomials \(z^j\bar z^k\) of total degree below \(N\) with \(j\ne k\) have integral zero on a regular \(N\)-gon by multiplication by a primitive \(N\)-th root of unity; the remaining monomials are radial. Hence for *any fixed unit normal* \(u\) the \(Q\)-profile moments agree through degree \(N-1\) with the profile of any chosen rotation of the regular polygon.

**Odd \(N\).** Choose the regular rotation with a supporting side facing \(+u\) and its opposite vertex facing \(-u\); its support is \([-R,\rho]\). Projection levels are paired by axial reflection except for the lone opposite vertex, so there are exactly \((N+1)/2\) levels and \(q=(N-3)/2\) interior knots. It has a tip on the left and a supporting edge on the right. By (1), a differing profile can have more than \(N-1\) sign changes only if \(k=1\) and that single tail is at the supporting edge. Indeed \(2(q+1)=N-1\), there is at most one edge tail, and when \(k=2\) its \(+2e\) is offset by \(-k\). Thus either the profiles are equal, or \(Q\) extends beyond the right reference edge and does not extend past the left tip. In both cases \(h_Q(u)\ge\rho\) and \(h_Q(-u)\le R\), where \(h_Q\) is the support function.

**Even \(N\), inner bound.** Choose the rotation with opposite supporting sides facing \(\pm u\). Its support is \([-\rho,\rho]\). All projections are paired by reflection, giving \(N/2\) levels and \(q=N/2-2\). Here \(2(q+1)=N-2\), and \(e\le k\). Thus \(k\le1\) forces at most \(N-1\) changes by (1). Any differing equal-moment profile must therefore extend strictly past both endpoints. If the profiles are equal their supports coincide. Either way \(h_Q(\pm u)\ge\rho\).

**Even \(N\), outer bound.** Choose the rotation with opposite vertices facing \(\pm u\). It has tips at both endpoints \(\pm R\), and \(N/2+1\) levels (both extremal vertices are unpaired), giving \(q=N/2-1\). Now \(2(q+1)=N\) and \(e=0\); any extension tail \(k\ge1\) would bound sign changes by \(N-1\), contrary to moment equality. Hence \(h_Q(\pm u)\le R\).

Since \(u\) was arbitrary, in both parities the comparison gives (also for an arbitrary compact convex competitor with positive area; no vertex cap was used yet)
\[
\rho\,\mathbb D\ \subseteq\ Q\ \subseteq\ R\,\mathbb D.
\]

## 3. Equality of the annular side count

Every side of \(Q\) has its supporting line at distance at least \(\rho\) from zero. Both of its endpoints have radii at most \(R\). Thus each endpoint direction forms an angle at most \(\arccos(\rho/R)=\pi/N\) with the outward normal to that side, because its normal coordinate is the side-line distance. The angular gap between consecutive vertices is therefore at most \(2\pi/N\). All these gaps are positive and sum to \(2\pi\) (the center is interior). With at most \(N\) vertices there must be exactly \(N\) and every gap must equal \(2\pi/N\). Equality forces vertices at radius \(R\) and every side at support distance \(\rho\). Thus \(Q\) is a rotation of \(P\), completing the normalized fiber result.

The argument uses only normalized moments, convexity of chord profiles, and support geometry. The distinct literature results reviewed include [Milanfar et al., Corollary 1](https://willsky.lids.mit.edu/publ_pdfs/110_pub_IEEE.pdf) on harmonic moments through \(2N-3\) for general reconstruction, and [Gravin et al.](https://arxiv.org/abs/1106.5723) on generic axial reconstruction. Neither states this regular-reference, normalized, rotation-orbit cutoff. It is independent of the separate raw polar-inertia minimum argument. No Lean formalization or prior-work priority claim is made.
