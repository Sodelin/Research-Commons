# Two tight four-line views permit at most twelve distinct centres

**Claim.** A nonzero signed planar finite atomic measure with distinct centers and nonzero signed masses, annihilated by four distinct unoriented linear projection directions, has at most twelve centers if two of those four directions have exactly four occupied projection lines. If the unordered menu is nonharmonic, the cap is ten. No convex separation or sign-count balance hypothesis is used. In particular, this rules out weighted \(7{:}7\) or \(6{:}7\) in every two-four-line profile, for every menu.

Use the two four-line forms as independent affine coordinates \(x,y\), and order the four \(x\) levels with gaps \(A,B,C>0\). Express the three transverse forms as \(y+s_i x\), using rescaling of each form separately, and order \(s_0<s_1<s_2\). One of these slopes is zero, the other four-line coordinate \(y\). Apply the known tight four-row cofactor theorem to the \(x\) rows: their upper consecutive height slopes are \(-s_0,-s_1,-s_2\) and lower consecutive slopes are \(-s_2,-s_1,-s_0\). Both upper and lower extreme centers belong to their rows, and their heights differ on every row because vanishing signed projection gives both signs there and centers are distinct. The upper/lower phase relation is unnecessary. Translate so the first lower height is zero, and write \(H>0\) for first upper height. All centers lie on the \(4\times4\) grid of the \(x\) and \(y\) levels, row by row between these extremes.

## Zero is an extreme transverse slope

By replacing \(y\) with \(-y\) and rescaling transverse forms by minus signs if necessary, suppose the slopes are \(0<a<b\), with the three values \(0,a,b\). Then the upper and lower row heights are
\[
U=(H,H,H-aB,H-aB-bC),\qquad
Q=(0,-bA,-bA-aB,-bA-aB).
\]
The extremal \(y\) levels are \(H\) and \(-bA-aB\). The other upper heights \(U_2>U_3\) and other lower heights \(Q_0>Q_1\) (indexing from zero) are strictly between them: for example \(U_3>Q_3\) and \(Q_0<H\). Since exactly two intermediate \(y\) levels exist, the two ordered pairs must coincide. Thus \(U_2=Q_0=0\), \(U_3=Q_1=-bA\), giving \(H=aB\) and \(C=A\). The allowed \(y\) levels within the four \(x\) rows then number respectively two, three, three, two. Their sum is ten.

## Zero is the middle transverse slope

Write slopes \(-u,0,v\) with \(u,v>0\). Upper and lower heights are
\[
U=(H,H+uA,H+uA,H+uA-vC),\qquad
Q=(0,-vA,-vA,-vA+uC).
\]
The extreme \(y\) levels are \(H+uA\) and \(-vA\). Both heights of each outer row (\(x_0,x_3\)) are strictly between these extremes, and each outer row has strictly ordered distinct lower and upper heights. Thus each outer row uses exactly the two intermediate \(y\) levels. It follows \(U_0=U_3\), \(Q_0=Q_3\), so \(uA=vC\) and \(vA=uC\), implying \(u=v\), \(A=C\). The menu is harmonic (transverse slopes \(-u,0,u\) alongside the anchor form at projective infinity). At the two outer \(x\) rows there are just two allowable levels, and the two inner rows allow all four. Hence at most twelve distinct centres.

This establishes the bounds without using either sign-hull phase or a fixed \(t\). It is a support cap, not a sharpness construction, and does not claim that a switch at either cap exists.
