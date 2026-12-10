# Two fixed X-rays: sharp generic moment degree for every strict polygon size

## Statement

Let \(N\ge3\) and fix any two distinct projective normals \(n_1,n_2\) in the plane. For a strictly convex \(N\)-gon \(P\), put
\[
M_{k,n}(P)=\int_P(n\cdot z)^k\,dz.
\]
For unit \(n\), this is \(\int s^k X_nP(s)\,ds\), the moment of its actual chord-length profile along the lines \(n\cdot z=s\). Nonunit normals only rescale rows. The degree-zero area is counted once.

Outside a proper real algebraic subset of the strict \(N\)-gon cyclic vertex chart, the two views' moments through degree \(N\) give a pairwise local Hausdorff-Lipschitz inverse against all nearby strict \(N\)-gons. In fact \(2N\) individual scalars suffice:
\[
(M_{k,n_1})_{0\le k<N},\qquad (M_{k,n_2})_{1\le k\le N}.
\]
At every reference, no neighborhood is injective using degree \(d<N\). Generically, for each \(0\le d<N\) the exact equal-data fiber has local dimension \(2N-2d-1\), including a curve at \(d=N-1\).

These are local, generic results, not global two-view uniqueness or universal stability at every reference.

## A reflected witness for the limiting mixed-moment map

Use coordinate normals initially. Define \(f\) by linear interpolation in one of the following two ways.
- If \(N=2m+2\), \(m\ge1\), set \(L=m+1\) and \(f(j)=j(m+1-j)\) for \(0\le j\le L\). Both ends are single tips.
- If \(N=2m+1\), \(m\ge1\), set \(L=m\) and \(f(j)=m^2-j^2\) for \(0\le j\le L\). The left end is a vertical support edge and the right end is a single tip.

The symmetric polygon \(0\le x\le L,\ |y|\le f(x)\) is strict: the upper graph slopes strictly decrease, \(f>0\) in the open interval, and the boundary turns strictly at the ends. Reflection \(S(x,y)=(x,-y)\) induces an involution on vertex velocities: reflect each velocity and move it to the reflected vertex. The plus and minus spaces each have dimension \(N\), since every paired node contributes two coordinates and each singleton tip one. The first variation for integrand \(p(x)\) is zero on the minus space; that for \(p(x)y\) is zero on the plus space, by reflection parity.

For either space, write \(a(x)\) for the first variation of the upper height at fixed \(x\) inside a graph cell. On an upper edge with slope \(s\), \(a\) is the affine interpolation of the endpoint values \(h_y-s h_x\). This follows by varying the segment parametrization and subtracting \(s\) times the \(x\)-variation to hold \(x\) fixed. At a kink the two different slopes make its two independent traces determine both \(h_x,h_y\). At a tip, a plus velocity has only \(h_x\), whose trace is \(-s h_x\) for \(s\ne0\), and a minus velocity has only \(h_y\), which is its trace.

In the plus space the lower graph variation is \(-a\), so the derivative tested by \(p(x)\) is the signed measure \(2a(x)\,dx\) in the interior. In the minus space the lower graph variation is \(a\), so the derivative tested by \(p(x)y\) is \(2f(x)a(x)\,dx\) there: differentiate the slice integral \((y_{\rm upper}^2-y_{\rm lower}^2)/2\). There are no atoms at tips. A direct justification covering all cases is the polygon shape derivative: integrate the test function along each edge against the outward normal velocity obtained by linear interpolation of the endpoint velocities. This follows by differentiating the edge strips; overlaps near the finitely many vertices have area \(O(t^2)\). On nonvertical edges this gives precisely the graph expressions.

The left support edge for odd \(N\) contributes an atom at \(x=0\). Let \(b\) be the upper support vertex's horizontal velocity and \(f_0=f(0)>0\). The lower vertex's horizontal speed is \(b\) in the plus space and \(-b\) in the minus space. The outward side is left, and the horizontal speed along the support segment is \(b\) in the first case and \(by/f_0\) in the second. Its atom mass is therefore \(-2f_0 b\) for the \(p(x)\) test or \(-2f_0^2 b/3\) for the \(p(x)y\) test. This identifies \(b\), and its upper left graph trace then recovers the other velocity component.

Thus the corresponding signed measure determines the velocity: zero measure implies zero graph variation and zero support atom, so the trace equations force all vertex velocities to vanish.

## Detecting either parity with \(N\) moments

A density affine on each of \(s\) cells has at most \(2s-1\) sign transitions, omitting zero portions. Each cell contributes at most one internal transition, and successive nonzero cells at most one additional transition. Multiplying by the positive interior weight \(f\) does not alter signs. Choose one simple polynomial root at each transition (in a zero gap if applicable) to get a polynomial with the density's sign almost everywhere, up to an overall sign. At a sign-changing knot put the root at the knot itself.

In the tip-tip case \(s=m+1\) and the resulting degree is at most \(N-1\). In the support-tip case \(s=m\); multiply the polynomial by \(x\) to kill the atom without changing the interior sign. Its degree is still at most \(2m=N-1\). The sign test produces a strictly nonzero integral for nonzero density; when the atom is the only nonzero component the constant detects it. Therefore the \(N\) tests \(\int_P x^k\) for \(0\le k<N\) detect the entire plus space, and the \(N\) tests \(\int_P x^k y\) for \(0\le k<N\) detect the minus space. The joint \(2N\)-row vertex Jacobian is invertible at the reflected witness.

## Two actual fixed directions and exact generic degree

Use \(x\) and \(x+\epsilon y\). The row operation
\[
\frac{M_{k,x+\epsilon y}-M_{k,x}}{k\epsilon},\qquad 1\le k\le N,
\]
converges in value and vertex derivative to \(\int_P x^{k-1}y\). With both degree-\(N\) rows available this directly gives full rank for small nonzero \(\epsilon\).

For the claimed \(2N\)-scalar selection, omit \(M_{N,x}\). There is a polynomial \(R(x)\) of degree \(<N\) whose first-variation row at the reflected reference agrees with \(M_{N,x}\): this last row is reflection-even, and the low \(x\)-moment rows form a basis of the plus dual. In the \(k=N\) divided difference subtract \(\int_P R(x)\) instead. At the reference its derivative has the same finite limit as the previous display, so the \(2N\) selected rows have full rank there for sufficiently small nonzero \(\epsilon\). This substitution is needed only for the rank witness at the reference.

An invertible linear map \(T\) sends this example to any prescribed pair up to nonzero normal scalings, since \(M_{k,n}(TP)=|\det T|M_{k,T^{\mathsf T}n}(P)\). Reverse the cyclic list if \(T\) reverses orientation. Since moment maps are polynomials of cyclic vertex coordinates by signed fan integration, a single nonzero minor gives the relatively open dense rank set with a proper algebraic exceptional set. One may also exclude projected ties and central references, each a proper algebraic condition on the strict chart. Selecting a square minor and applying the inverse function theorem gives local vertex Lipschitz stability; coordinate error bounds Hausdorff distance by convexity. Hausdorff-near strict \(N\)-gons have one vertex in each of \(N\) disjoint neighborhoods of the exposed reference vertices, so may be cyclically labelled in the same chart. To see the matching, choose a supporting normal uniquely exposing each reference vertex. Its support gap outside that vertex's neighborhood forces a maximizing competitor vertex in the corresponding neighborhood for sufficiently close competitors. The count \(N\) then makes the matching bijective. On a fixed profile interval \([-R,R]\) the moment errors are bounded by \(R^k\) times the respective \(L^1\) errors.

For \(d<N\) all \(2d+1\) rows of the degree-\(d\) pair are a subset of the exhibited independent rows. They have full row rank generically, and the submersion theorem gives the exact local fiber dimension \(2N-2d-1\). Even at exceptional references there can be no injective low-degree neighborhood: embedding the \(2d+1\) outputs in \(\mathbb R^{2N}\) contradicts invariance of domain. Polygon bodies rather than only labels vary because labels are fixed locally. A single ray cannot be locally injective even with its full profile, since translating parallel to its measured lines preserves that profile.

## Sharp near-parallel conditioning at the reflected witnesses

With the full two-view menu, including both degree-\(N\) rows, the displayed divided differences have Jacobians converging uniformly near the witness to those of the invertible limiting mixed-moment map. These divided differences are polynomials in \(\epsilon\) with a regular extension through zero. Choose one sufficiently small convex vertex neighborhood on which the transformed Jacobian differs from its limiting witness matrix by less than half its least singular value for all sufficiently small \(|\epsilon|>0\). Integrating along each vertex segment gives a uniform lower bound for transformed data distance in terms of vertex distance. Undoing the row operations bounds Hausdorff error by \(C|\epsilon|^{-1}\) times the maximum actual moment error. Unit-normal calibration only changes the constants by bounded factors.

This order is necessary on any neighborhood of the reference. Take a nonzero reflection-odd velocity \(h\). The \(x\) derivatives all vanish, while \(|D_hM_{k,x+\epsilon y}|\le C_1|\epsilon|\) for the finite menu by polynomial expansion. At a vertex with \(h_i\ne0\), take a supporting unit normal in the interior of its normal cone with \(n\cdot h_i\ne0\). The vertex remains uniquely exposed for small perturbations, so the Hausdorff distance from the reference is at least \(|t|\ |n\cdot h_i|\) for the polygon with vertices moved by \(th\). Dividing any local Lipschitz estimate by \(|t|\) and passing to zero gives a lower bound \(c|\epsilon|^{-1}\) on its constant. This is sharp local conditioning at the displayed shapes, not a uniform angle constant across all \(N\)-gons.

## Context

Gardner, [*Geometric Tomography*, Chapter 1](https://www.cambridge.org/core/books/abs/geometric-tomography/parallel-xrays-of-planar-convex-bodies/68A1B134067A8A4CF4AD3014BAF55A93), discusses global and adaptive full-X-ray determination. Gravin–Lasserre–Pasechnik–Robins [recover vertices from axial moments](https://arxiv.org/abs/1106.5723) with a matching scheme in \(d+1\) directions in their global reconstruction setting. Collowald–Cuyt–Hubert–Lee–Salazar Celis [develop numerical reconstruction from directional moments](https://storre.stir.ac.uk/handle/1893/29147), including nearby-direction matching. The focus here is the exact two-direction finite-moment degree for a generic local inverse; we make no priority claim beyond the cited comparisons. The proof is analytic, not Lean-compiled.
