# Telescoping exact three-ray switching family near noncentral grid references

This gives a self-contained strengthening of the companion explicit \(P_t\) construction. Take six real numbers \(x_0,\ldots,x_5\) with equal alternating sums
\[
 x_0+x_2+x_4=x_1+x_3+x_5=L.
\]
With indices modulo six, let \(P\) have cyclic vertices \(p_i=(x_i,x_{i-2})\); assume this is a strictly convex hexagon in counterclockwise order. Then its full \(x\)-profile equals its full \(y\)-profile, and its transpose \(Q\) has exactly the same three complete profiles along \(x,y,x+y\). The conclusion includes a whole local family of strict noncentral pairs, not merely a single tangent.

For a normal \(n\), the signed-triangle moment generating series of this hexagon is the sum of \(\det(p_i,p_{i+1})/[2(1-s\,n\cdot p_i)(1-s\,n\cdot p_{i+1})]\). This follows by integrating the monomial over the signed fan triangle from the origin; the coefficient of \(s^d\) is \(\binom{d+2}{2}\mu_d\). Set \(C_i=\det(p_i,p_{i+1})=x_i x_{i-1}-x_{i+1}x_{i-2}\). In the \(y\)-series reindex by two to use the same denominators as in the \(x\)-series. The numerator weight in their difference is
\[
 C_i-C_{i+2}
 =x_i(x_{i-1}+x_{i+3})-x_{i+1}(x_{i-2}+x_{i+2})
 =L(x_i-x_{i+1}).
\]
The last identity uses the common parity sum in both parities, including the subtraction of \(x_{i+1}\) in the first pair and \(x_i\) in the second. The series difference vanishes termwise after summation by telescoping:
\[
 \frac{s(x_i-x_{i+1})}{(1-sx_i)(1-sx_{i+1})}
 =\frac1{1-sx_i}-\frac1{1-sx_{i+1}}.
\]
Thus all actual moments of the two projected width measures agree. Compactly supported measures are determined by all moments, and continuity of interior widths with the corresponding one-sided support limits yields equality of the actual profiles. Reflection about \(x=y\) exchanges \(x,y\) and preserves the \(x+y\) profile, completing the proof.

For explicit distinct noncentral examples near every grid-diagonal reference \(u=v\ne1/2\), take \(x=(u+t,1+t,1,u,0,0)\). The strict reference at \(t=0\) persists for small \(t\), and \(P_t\) and its transpose are distinct for nonzero \(t\) because their vertices near \((u,0)\) differ. An arbitrary fixed three-line menu is transferred by projectivity. This argument avoids inferring profile equality from any unspecified generic uniqueness result; no novelty attribution to the classical general existence of three-view ambiguity is made.

## Direct geometric explanation

There is an even shorter proof of profile equality. The map \(T(x,y)=(L-x-y,x)\) has determinant one and order three, and \(T(p_i)=(L-x_i-x_{i-2},x_i)=(x_{i+2},x_i)=p_{i+2}\) by the common alternating sum. Thus \(T\) preserves the polygon and maps its individual \(x\)-level fiber to the corresponding \(y\)-level fiber. Its linear part sends the vertical unit vector to the negative horizontal unit vector, so the two fiber lengths agree, including any supporting edge. The transpose preserves \(x+y\) and exchanges \(x,y\). The determinant telescoping above records the resulting equality at the moment coefficient level; the companion Lean proof checks that algebra over integers, not the geometry.
