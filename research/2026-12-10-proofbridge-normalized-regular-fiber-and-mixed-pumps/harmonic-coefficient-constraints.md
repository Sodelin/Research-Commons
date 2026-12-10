# Necessary exact algebraic constraints on the normalized regular polygon fiber

This is a partial reduction, not a proof of the full normalized regular fiber for \(N\ge5\). Let \(P\) be a centered regular \(N\)-gon and \(Q\) a positive-area convex polygon with at most \(N\) extreme vertices, sharing its probability-normalized mixed moments through degree \(N-1\). Then \(Q\) has exactly \(N\) vertices. If \(q(z)=\prod_i(z-z_i)=z^N+\cdots+c_2z^2+c_1z+c_0\) is the complex vertex polynomial of \(Q\), then \(c_1=c_2=0\). Equivalently \(\sum_i z_i^{-1}=\sum_i z_i^{-2}=0\). Its first as-yet-unmeasured pure complex moment satisfies
\[
\mathbb E_Q[z^N]=-\frac{2c_0}{(N+1)(N+2)}.
\]
In particular, for \(N=5\) an additional geometric assumption that all candidate vertices are on a circle **centered at the measured centroid** forces the candidate to be a rotation of the regular reference. Circularity itself is not proved.

Indeed the measured first moment puts the centroid of \(Q\) at zero, strictly inside the polygon, so every vertex is nonzero. Let \(z_i\) be listed counterclockwise, and \(\lambda_i=(\bar z_{i+1}-\bar z_i)/(z_{i+1}-z_i)\). Define \(w_i=(\lambda_i-\lambda_{i-1})/(2\mathrm i)\) and \(\mu_j=\sum_i w_i z_i^j\). For each \(k\ge0\), Green's formula on the straight edges gives
\[
\int_Q z^k\,dA=\frac{\mu_{k+2}}{(k+1)(k+2)}.
\]
To see it, write the integral as \((2\mathrm i)^{-1}\oint z^k\bar z\,dz\), integrate by parts once around the closed polygon, and then use \(d\bar z=\lambda_i\,dz\) on edge \(i\). Also \(\mu_0=0\) by telescoping, and \(\mu_1=0\) since \(\sum_i\lambda_i(z_{i+1}-z_i)=\sum_i(\bar z_{i+1}-\bar z_i)=0\). In particular \(\mu_2=2A_Q\ne0\). Regular rotational symmetry and normalized moment equality imply \(\mu_3=\cdots=\mu_{N+1}=0\), irrespective of the unknown area.

If \(Q\) had \(n<N\) vertices and characteristic polynomial \(q_n\) with constant term \(c_0\ne0\), the power-sum recurrence at index \(n+2\) would have only \(c_0\mu_2\) nonzero, a contradiction, since \(n+2\le N+1\). Thus \(n=N\). The recurrence at indices \(N\) and \(N+1\) now gives \(c_2\mu_2=0\) and \(c_1\mu_2=0\); at \(N+2\) it gives \(\mu_{N+2}=-c_0\mu_2\), as claimed.

Finally, if \(N=5\) and \(|z_i|=R\) for all \(i\), the scaled monic polynomial \(R^{-5}q(Rz)\) is self-inversive: it is a nonzero constant multiple of \(z^5\overline{R^{-5}q(R/\bar z)}\), because all its roots lie on the unit circle and the polynomials have the same roots. Hence vanishing coefficients of degrees 1 and 2 imply vanishing degrees 4 and 3, and the roots are a rotated regular pentagon. The measured normalized second moment fixes its radius by scaling. This does not establish a radius equality or regularity for general \(N\ge5\) candidates lacking the centered circle assumption. Analytic proof, not Lean-compiled.
