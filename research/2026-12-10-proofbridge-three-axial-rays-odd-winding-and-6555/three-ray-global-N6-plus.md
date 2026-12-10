# Three equally spaced axial rays identify the regular orbit for every N at least six, without cubic data

Let \(P_*\) be regular with \(N\ge6\) vertices and let \(Q\) be a positive-area convex polygon with at most \(N\) extreme vertices. In three fixed equally spaced projective normal directions \(\alpha,\alpha+\pi/3,\alpha+2\pi/3\), measure only probability-normalized directional moments of degrees \(1,2,4\). Equality to the reference data identifies its whole rotation orbit globally (the means fix its center and covariance fixes scale). No third or missing fourth tensor coefficients are needed. Two actual degree-\(N\) phase rows with \(\sin(N(\alpha_2-\alpha_1))\ne0\) fix orientation on that orbit. Moreover arbitrary competitors with small nine-row residual are \(O_N(\sqrt\delta)\) near the reference orbit, with constants depending on the reference units.

The geometric theorem is stronger: among at-most-\(N\)-gons with isotropic covariance, the scale-free polar ratio \(K(Q)=A J/I^2\) is minimized uniquely by the regular \(N\)-gon for \(N\ge6\). No cubic symmetry is assumed, and this does not assert the unrestricted anisotropic theorem.

## 1. A support bound with no skew assumption

Center \(Q\) at its probability centroid. A one-dimensional marginal has concave piecewise affine density on its support \([-a,b]\). It is a mixture of fixed-endpoint triangular densities, with random mode \(Z\). (Use one tent per downward slope break plus tents with modes at endpoints for the endpoint chord.) A triangle marginal with values \(-a,b,Z\) is their affine combination under uniform simplex coordinates. Setting \(m=b-a,q=ab\), the first two moments and centering yield
\[
\mathbb E Z=-m,\qquad 6\sigma^2=q+\mathbb E Z^2 .
\]
The mode support inequality \((Z+a)(b-Z)\ge0\) gives \(\mathbb E Z^2\le q-m^2\); also \(\mathbb E Z\in[-a,b]\) gives \(a/2\le b\le2a\). Consequently
\[
6\sigma^2\le 2ab-(b-a)^2=4ab-a^2-b^2\le3a^2.
\]
Reversing the normal gives \(a,b\ge\sqrt2\sigma\). Thus \(Q\) contains the covariance ellipsoid with support \(\sqrt{2\,u^\top\operatorname{Cov}(Q)u}\).

## 2. A flattened support forces too large a radial deficit

Write \(\mu=I/A\), and rescale to \(2\mu=1\). With angular averaging \(\mathbb E_\theta\), put \(S(\theta)=\rho(\theta)^2\) for the squared polar radius. Polar integration gives
\[
\mathbb E_\theta S^2=\mathbb E_\theta S\le1,\qquad
\frac34K(Q)-1=
\frac{\mathbb E_\theta[S(S-1)^2]}{\mathbb E_\theta S}.
\]
(The inequality is Jensen.) Isotropic covariance implies \(S\ge1/2\) by section 1, and sufficiently small covariance perturbation still ensures \(S>1/3\).

Let \(u=677/1000\), and suppose a supporting line is at distance squared at most \(u\). On the angular sector \(|\theta|\le\arccos\sqrt u\) about its outward normal, one has \(1/3<S(\theta)\le u\sec^2\theta\le1\). Since \(s(1-s)^2\) is decreasing on \([1/3,1]\), integration, with \(t=\tan\theta\), yields
\[
\begin{aligned}
\frac34K(Q)-1
&\ge\frac1{\pi}\int_0^{\arccos\sqrt u}
u\sec^2\theta(1-u\sec^2\theta)^2\,d\theta\\
&=\frac8{15\pi}\sqrt u(1-u)^{5/2}>\frac1{125}.
\end{aligned}
\]
For the last strict bound, use \(\pi<22/7\) and square: the exact integer check is
\[
64\cdot49\cdot677\cdot323^5\cdot125^2
>225\cdot484\cdot1000^6.
\]
The regular ratio \(K_N=(4/5)(7+6c+2c^2)/(2+c)^2\), \(c=\cos(2\pi/N)\), decreases with \(N\ge4\), and \(K_6=168/125\), so \((3/4)K_N-1\le1/125\) for \(N\ge6\). Thus any competitor with \(K(Q)\le K_N\) contains a disk of squared radius greater than \(2u\mu\) in its original units. The same is true for all sufficiently small departures above \(K_N\), by the strict rational margin. This cap test uses only covariance close to scalar, not measured odd moments.

## 3. Clip and compare

Put \(b=2u=677/500\), and \(r^2=b\mu\). The same-area regular \(N\)-gon also contains the disk of radius \(r\), since any at-most-\(N\)-gon containing that disk has area at least \(Nr^2\tan(\pi/N)\) by circumscribed area minimization (move each support inward and apply Jensen to outward-normal half-angle tangents). The radial function \(s^4-2r^2 s^2\), made constant for \(s\le r\), is nondecreasing. Fejes Tóth's monotone polygon moment comparison at fixed area now gives
\[
J\ge J_0+2r^2(I-I_0),
\]
since both polygons' clipping disk corrections are identical. Here \(I_0,J_0\) are the same-area regular integrals; primary source: [Gruber's analytic proof, equations (3),(7)](https://www.dmg.tuwien.ac.at/gruber/gruber_arbeiten/short1.pdf). The usual quadratic comparison gives \(D=1-I_0/I\ge0\) with equality only at regular. Rearrangement gives
\[
K(Q)-K_N\ge 2(b-K_N)D+K_ND^2.
\]
Since \(b-K_N\ge1/100\), \(K(Q)\le K_N\) forces equality and regularity. This establishes rigidity and a linear-in-deficit estimate for all competitors in the margin of section 2.

## 4. Three actual projection batches and robustness

The three first and second moment evaluations recover the mean and covariance (homogeneous polynomial interpolation of degrees one and two). The fourth angular harmonics cancel:
\[
\sum_{j=0}^2(n_{\alpha+j\pi/3}\cdot z)^4=\frac98|z|^4.
\]
Thus the three fourth measurements recover the raw radial fourth; after exact centering from matching first moments this is the needed value. All reference rotations have exactly the same nine data rows for \(N\ge6\), because degrees below \(N\) have no rotation-sensitive harmonic.

For noisy rows, first moments recover the centroid to \(O(\delta)\), second moments recover covariance to \(O(\delta)\), and raw-to-centered polar fourth conversion costs \(O(\delta)\). In the last step the bodies lie in a uniform bounded disk: normal projection width is at most \(\sqrt{24}\sigma\), following by mapping a concave marginal to \([-1,1]\) and using \(\operatorname{Var} X=(1+\mathbb E Z^2)/6-(\mathbb E Z)^2/9\ge1/6\) for its tent mixture. Thus the cap assumptions hold, and \(D=O(\delta)\).

For completeness \(D\) quantitatively controls shape: in the centroid fan let \(a_i,\theta_i,r_i\) be successive sector areas, angles, and vertex radii, \(p_i=a_i/A\), \(g_i=3\sin\theta_i/(2+\cos\theta_i)\), \(G=\sum g_i\), \(G_N=N g(2\pi/N)\). The exact second-moment decomposition is
\[
\frac{D}{G_N(1-D)} = \frac1G-\frac1{G_N}
 +\sum_i\frac{(p_i-g_i/G)^2}{g_i}
 +\frac1{6A^2}\sum_i a_i(r_i-r_{i+1})^2.
\]
All terms are nonnegative. A fixed positive gap for fewer than \(N\) vertices excludes them for small \(D\). Strict concavity of \(g\), with negative second derivative at \(2\pi/N\), makes \(\sum_i(\theta_i-2\pi/N)^2=O_N(D)\). The next two terms give \(p_i=1/N+O_N(\sqrt D)\) and \(r_i-r_{i+1}=O_N(\sqrt{AD})\); from \(r_i r_{i+1}=2a_i/\sin\theta_i\) all radii approximate those of the same-area regular \(N\)-gon to \(O_N(\sqrt{AD})\). The identity \(A=G_N\mu(1-D)\) and the measured covariance fix area within \(O(\delta)\). Match the initial vertex angle and sum angular discrepancies to obtain the claimed global-small-residual Hausdorff estimate.

## Scope

For \(N=5\) this particular cap estimate does not suffice: the regular ratio has \((3/4)K_5-1\approx0.01791\), rather than at most \(0.008\). No pentagon theorem without cubic data is asserted here. Analytic proof plus exact integer inequality, not fully Lean-formalized.

For lower ray counts and why the equally spaced design matters, see [the local axial classification](degree-four-axial-menus.md). The cap margin is the exact integer inequality checked in `AxialAndOddArithmetic.lean`; the integration and geometric comparison are analytic.
