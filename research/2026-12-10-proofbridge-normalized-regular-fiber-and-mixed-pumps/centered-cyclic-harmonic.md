# Centered cyclic competitors in every normalized regular-polygon fiber

For every N>=3, let P be a centered regular N-gon and Q a positive-area convex polygon with at most N vertices. Suppose Q shares its normalized mixed moments through degree N-1 and Q's vertices lie on a circle centered at the measured centroid. Then Q is a rotation of P. With the circle condition removed this does not prove the general normalized fiber for N>=5.

The shared pure moments vanish in degrees 1 through N-1. The Green recurrence in the companion note excludes fewer vertices and gives exactly N vertices. The centroid is zero; normalize the radius to one. Write z_i=exp(i phi_i), use increasing cyclic lifts phi_(i+N)=phi_i+2pi, and let g_i=phi_(i+1)-phi_i. Since 0 is strictly inside Q, each g_i is in (0,pi); a gap >=pi would put every vertex in a closed half-plane through 0. Sum_i g_i=2pi.

Green's identity gives quadrature weights c_i=w_i z_i^2/(2A) for evaluation at zero on polynomials of degree at most N-1. For inscribed vertices, the complex edge slope is -1/(z_i z_(i+1)). Consequently w_i z_i^2 = sin((g_(i-1)+g_i)/2) exp(i(g_(i-1)-g_i)/2), whose amplitude is strictly positive. Thus one phase representative of c_i is alpha_i=(g_(i-1)-g_i)/2.

The Lagrange weights are c_i=prod_{j=i+1}^{i+N-1} (-z_j)/(z_i-z_j). For each difference delta=phi_j-phi_i in (0,2pi), that factor is exp(i(delta/2-pi/2))/(2 sin(delta/2)), again with positive amplitude. Another phase representative is beta_i=(sum_{j=i+1}^{i+N-1}(phi_j-phi_i)-(N-1)pi)/2. Consecutive increments are beta_(i+1)-beta_i=pi-Ng_i/2, since the cyclic lift adds 2pi as the window shifts.

Equating alpha and beta increments modulo 2pi yields integers k_i with

    (N+2)g_i - g_(i-1) - g_(i+1) = 2pi + 4pi k_i.

The left side is strictly greater than -2pi: all gaps positive, each neighbor strictly below pi. Therefore k_i>=0. Summing gives 2pi N on the left and 2pi N+4pi sum k_i on the right, so all k_i=0. At a maximal gap the left side is at least N*gmax, whence gmax<=2pi/N. The mean is 2pi/N and all gaps equal it. Finally the measured normalized second radial moment fixes the radius for a regular polygon by scaling. This proves the classification, under the explicit centered circle hypothesis, using only pure moments for regularity.

Credit: the earlier Green weights and recurrence are classical; see [Milanfar et al. (1995), eqs. (14), (20)–(28)](https://willsky.lids.mit.edu/publ_pdfs/110_pub_IEEE.pdf) and [Burman–Fröberg–Shapiro (2021)](https://doi.org/10.1093/imrn/rnz394) for the equivalent rational transform. No priority claim for the Green formulation or Lagrange consequence. Analytic proof and independent root check, not Lean-compiled. The phase proof subsumes the separate centered cyclic pentagon and hexagon arguments.
