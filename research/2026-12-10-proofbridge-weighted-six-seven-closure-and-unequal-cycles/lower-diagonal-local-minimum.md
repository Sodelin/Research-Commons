# The lower diagonal candidate is a strict local minimum along its quartet branch

Let \(c=(1+\sqrt{17})/4\) and take the sorted singular shape arc from the previous exact connected degree-six obstruction result. At its \(a=b=c\) endpoint, the deletion-zero quartet (delete the unique negative projective slope before moving to the fixed finite chart) has larger ratio \(\alpha_0\). It is a **strict local minimum along this particular quartet branch** of the singular curve. This does not assert that the global interval endpoint \(L_*\) equals \(\alpha_0\).

Near the diagonal write
\[
 a=\sigma(\tau)+\tau/2,\qquad b=\sigma(\tau)-\tau/2,
 \qquad \sigma(0)=c.
\]
The determinant equation \(D(a,b)=0\) is symmetric in \(a,b\). Its derivative \(D_a+D_b\) at this endpoint is nonzero (verified by the exact replay), so the implicit function theorem gives an even smooth \(\sigma\). In particular \(\sigma'(0)=0\) and 
\[
 \sigma''(0)=-\frac{D_{aa}-2D_{ab}+D_{bb}}{4(D_a+D_b)}\ \Big|_{a=b=c}.
\]
Swapping \(a,b\) corresponds to exchanging the two spatial axes and cyclically relabeling/reversing the central vertex list. The odd null line is unique, so its five angular roots are mapped by reciprocal slope. Near this endpoint the one negative slope remains unique; deletion of that root is therefore preserved under the swap, including the induced permutation of the positive four slopes. Larger cyclic cross ratio is projectively invariant. The branch \(R_0(\tau)\) is consequently even, giving \(R_0'(0)=0\).

Let \(z_1<z_2<z_3<z_4\) be the four positive original slopes, and write \(F(a,b,z)\) for the cofactor-null quintic at \(U=1,V=z\). They remain simple near the endpoint by the previous rank/root certificate. Differentiation of \(F(a(\tau),b(\tau),z_i(\tau))=0\) gives
\[
 z_i'=-\frac{F_a-F_b}{2F_z},\qquad
 z_i''=-\frac{F_{zz}(z_i')^2+(F_{za}-F_{zb})z_i'+
 (F_{aa}-2F_{ab}+F_{bb})/4+(F_a+F_b)\sigma''}{F_z}
\]
at \(\tau=0\). The larger ratio of these four slopes is
\[
 R_0=\frac{(z_3-z_1)(z_4-z_2)}{(z_2-z_1)(z_4-z_3)}
\]
near the endpoint, because the complementary ordinary cyclic ratio lies strictly below 2 there. Thus each log term's second derivative is \(d''/d-(d'/d)^2\) for the corresponding positive difference \(d\).

The standalone checker regenerates the exact cofactor quintic, reduces all evaluation polynomials in \(\mathbb Q[c]\) modulo \(2c^2-c-2\), and encloses the derivative expressions by exact rational intervals using the previously certified positive slope brackets. It verifies the exact strict inequality \((\log R_0)''(0)>1\); the resulting enclosure displayed numerically was [1.0465555257438883, 1.0477930064752399]. The verified positive second derivative and zero first derivative prove a strict local minimum. Only the final numerical formatting is floating point.
