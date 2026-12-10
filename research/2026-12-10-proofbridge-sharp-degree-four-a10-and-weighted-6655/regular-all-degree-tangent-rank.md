# Exact regular-reference tangent rank through every degree

Let \(P\) be a regular \(N\)-gon, \(N\ge4\). The vertex Jacobian rank for **complete** planar moments through degree \(d\) is the same raw and probability-normalized for \(d\ge2\), namely
\[
r_d=
\begin{cases}
\min(2N-1,4d-3),&2\le d<N,\\
2N,&d\ge N.
\end{cases}
\]
At degree one the rank is 3 raw and 2 normalized; degree-zero ranks are 1 and 0. In particular the first complete mixed degree whose tangent kernel is only rotation is \(d_*=\lfloor N/2\rfloor+1\). This is a **regular-reference differential** rank, not the generic rank at unrestricted shapes. The earlier degree-four regular rank is its \(d=4\) instance.

## Fourier reduction

Use the edge derivative formula from the [companion degree-four rank note](degree-four-rank-and-stability.md). At circumradius one take \(h=2\pi/N\), \(c=\cos(h/2)\), \(s=\sin(h/2)\), and \(w(u)=c+\mathrm i s u\), \(-1\le u\le1\). A test of angular frequency \(\ell\) contributes only to the corresponding two radial and tangential vertex Fourier amplitudes. Its edge pair is \((A,B)\), where \(A=\int_{-1}^1F(u)\,du\) and \(B=\int_{-1}^1u F(u)\,du\) for its restriction after removing the edge phase. Sending \((A,B)\) to the two velocity coefficients is the fixed invertible matrix
\[
\begin{pmatrix}
sc\cos(\ell h/2)&-\mathrm i sc\sin(\ell h/2)\\
\mathrm i s^2\sin(\ell h/2)&-s^2\cos(\ell h/2)
\end{pmatrix}.
\]
Frequencies that differ by \(N\) change this matrix by a common sign. For \(0<|\ell|<N\) the corresponding bulk moments vanish at the reference, so normalization only rescales these rows. Frequency zero is one real radial scale mode for \(d\ge2\), with rotation invisible; at degree \(N\) the pure complex phase detects rotation by the already computed nonzero \(N\)-th moment.

## Two rows in a harmonic block are enough, including high frequencies

For any \(1\le\ell<N\), the pure test \(w(u)^\ell\) and its radial multiplier \(w(u)^\ell|w(u)|^2\) give independent edge pairs. Write, for \(0<u\le1\), \(w(u)=r(u)e^{\mathrm i\theta(u)}\), with \(0<\theta(u)\le h/2\). The relevant pair is twice the integral over the positive half of \(r^\ell\cos(\ell\theta)\), and twice \(\mathrm i\) times the integral of \(u r^\ell\sin(\ell\theta)\). Multiplication by \(|w|^2\) weights both by the strictly increasing function \(r(u)^2\).

In their determinant, pair the double integral for \(u>v>0\) with its swap. Up to a positive real factor times \(\mathrm i\), its integrand is
\[
(r(u)^2-r(v)^2)\,r(u)^\ell r(v)^\ell\,
\sin(\ell\theta(u))\sin(\ell\theta(v))\,
\{u\cot(\ell\theta(v))-v\cot(\ell\theta(u))\}.
\]
All factors are positive. For the last one, \(\cot(\ell\theta(u))/u\) is strictly decreasing: its derivative has sign opposite to
\[
\ell u\theta'(u)+\sin(\ell\theta(u))\cos(\ell\theta(u))
=\tfrac12[\ell\sin(2\theta(u))+\sin(2\ell\theta(u))]>0.
\]
Here \(u\theta'(u)=\sin\theta(u)\cos\theta(u)\) since \(\tan\theta(u)=su/c\). For \(\ell=1\) positivity is immediate; for integer \(\ell\ge2\) use \(|\sin(\ell x)|<\ell\sin x\) when \(0<x<\pi\), by the geometric sum of distinct unit phases. The sine factors are positive because \(0<\ell\theta\le\ell\pi/N<\pi\). Thus the determinant is nonzero for every such \(\ell\).

The pure test also has
\[
A_\ell=\frac{2\sin((\ell+1)\pi/N)}{s(\ell+1)}\ge0,\qquad
B_\ell/\mathrm i>0
\]
for \(1\le\ell<N\), with \(A_\ell=0\) only at \(\ell=N-1\). The negative-frequency conjugate has opposite \(B/\mathrm i\). Hence a positive and a negative pure frequency in the same residue class modulo \(N\) give independent pairs (their absolute indices add to \(N\), so both \(A\)'s cannot be zero for \(N\ge4\)). For the self-conjugate frequency \(N/2\) when \(N\) is even, the matrix has cosine zero and sine one. A single pure complex row already detects both real variables because its radial coefficient is real nonzero and its tangential coefficient imaginary nonzero.

## Counting ranks

For \(2\le d\le\lfloor N/2\rfloor\), positive frequencies \(1,\ldots,d-2\) have both the pure and radial-multiplied tests and contribute four real ranks each with their negative conjugates. The last two frequencies \(d-1,d\) have just pure tests and give two real ranks each; the latter remains true for the possible self-conjugate \(d=N/2\). There are no other nonzero blocks, and the zero block has rank one. Thus \(r_d=4d-3\).

For odd \(N=2q+1\), at \(d=q+1\) frequencies through \(q-1\) have the radial multiplier and the last positive residue \(q\) aliases the independently useful \(-(q+1)\), filling it. For even \(N=2q\), at \(d=q+1\) frequencies through \(q-2\) have both rows, \(q-1\) aliases \(-(q+1)\), and \(q\) is self-conjugate as above. Thus all nonrotation modes have full rank from this degree onwards. Below degree \(N\) the regular rotation orbit has constant data, so its tangent remains the only kernel. Degree \(N\) detects it.

## Consequences for orientation calibration

For \(N\ge5\) the normalized regular orbit is already the exact global fiber at complete degree four. If one insists on exactly two added degree-\(N\) orientation scalars, the minimum complete baseline degree for both global orientation identification and unrestricted local pairwise Lipschitz is therefore \(\max\{4,\lfloor N/2\rfloor+1\}\) **among degree-at-least-four baselines**. At that degree the baseline has only the rotation kernel and two independent harmonic phases fill it. At smaller degrees in the stated range the nullity is at least three, so two extra scalar rows cannot give full rank. No claim is made here about alternate baselines below degree four combined with extra data.

More generally for any complete normalized baseline \(4\le d<N\) at a regular \(N\)-gon, the exact minimum number of calibrated added scalar measurements for simultaneous global identification and local Lipschitz is \(\max\{2,2N-r_d\}\). The lower bounds are derivative nullity and the compact rotation-circle obstruction to one scalar. Generic shifted degree-\(N\) directional scalars suffice by the calibrated theorem: the edge-product degree-\(N\) family spans all null tangent duals, and distinct rotations differ in some phase already at degree \(N\). No priority claim or Lean formalization is asserted.
