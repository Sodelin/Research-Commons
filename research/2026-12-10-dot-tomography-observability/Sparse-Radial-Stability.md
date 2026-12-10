# Sparse fixed-view stability on a bandlimited radial class

Nolan Downard and Dot, 2026-12-10. Hand proof; finite verification supplements it. This is an explicit conditional result, not a solution of [Gardner Problem 1.5](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6).

## Exact local angle criterion

Let convex planar bodies have radial functions r,t about the same known origin, real trigonometric polynomials of degree at most N≥1, each within δ of 1 in sup norm. Orient the first normal at 0, and write X_a for the full parallel profile with normal angle a. For a finite menu of normals including 0 set σ=min_{1≤j≤N} max_a |sin(ja)|.

If σ>0, then for sufficiently small explicitly bounded δ, r,t are recovered stably from the profiles in L¹. If σ=0, distinct smooth strictly convex near-disk bodies in this class have identical profiles at every menu direction. No symmetry of the input bodies is assumed.

For j≥1 take the order-j Chebyshev moment of X_a at 0 and at a normal a_j attaining the max in σ's definition for that j; take mass once. Writing T_j for the Chebyshev polynomial, polar coordinates give the moment
`M_j^a(r)=∫_0^{2π}∫_0^{r(θ)} s T_j(s cos(θ−a)) ds dθ`.
Its derivative at the unit disk is `f ↦ ∫ f(θ) cos(j(θ−a)) dθ`. For f=c₀+Σ(A_j cos(jθ)+B_j sin(jθ)), the linear measurements are 2πc₀, πA_j, and π(A_j cos(ja_j)+B_j sin(ja_j)). Consequently ‖f‖∞≤K‖Df‖∞ with K=1/(2π)+(N/π)(1+2/σ).

Let A and B be the maxima over j=0,…,N of |T_j| and |T′_j| on [−3/2,3/2], and C=A+(3/2)B. The second derivative of the inner primitive in its upper endpoint is bounded by C on [1/2,3/2]. Integrating the derivative error along the segment between r(θ) and t(θ) gives
`‖M(r)−M(t)−D(r−t)‖∞ ≤ 2πCδ‖r−t‖∞`.
Assume δ≤min(1/2,1/(4πKC)) and absorb; since the profiles are supported in [−3/2,3/2], ‖r−t‖∞≤2KA max_a ‖X_a(r)−X_a(t)‖₁. The Hausdorff distance is at most ‖r−t‖∞ by radial matching; polar area gives |K_r△K_t|≤3π‖r−t‖∞.

For resonance choose j with sin(ja)=0 at every a. Reflection in each normal axis sends 1+s sin(jθ) to 1−s sin(jθ) and fixes each measured line setwise, so all profiles agree. The radial functions stay positive and have positive curvature for small s by the numerator r²+2(r′)²−r r″. A single second normal π√2 avoids all finite-degree resonances. This result does not assert a uniform bound in N.

## Near-resonance cannot be ignored

Take those same two radial functions with s small, without requiring resonance. Their symmetric difference is 8s by polar area. They have Hausdorff distance 2s: at a radial sine maximum both radial derivatives vanish, so that radial direction supports each body and their support values differ by 2s. Reflect the plus body in a normal a; its profile is unchanged. The reflected radial difference against the minus body is 2s sin(ja) cos(j(a−θ)), and the radial sum is 2+2s cos(ja)sin(j(a−θ)). The odd term integrates to zero in the polar area formula, giving symmetric difference 8s|sin(ja)|. The L¹ profile difference is no greater than that area by Fubini. This proves a required inverse constant at least 1/σ for symmetric area, or 1/(4σ) for Hausdorff distance.

In particular there exist fixed four-view menus that determine every convex body exactly but have no positive Hölder exponent for L¹ profile error, even in arbitrarily small C²-neighborhoods of the unit disk with uniformly positive curvature. To see this take normal angles 0<a₁<a₂<a₃<π/4, with 0 included separately. For each positive integer k,m the condition that some q≥m has max_i dist(q a_i/π,Z)<q^{−k} is open dense, by arbitrarily fine rational grids. Also the slope cross-ratio of the four normals is transcendental on a residual set, since each fixed algebraic level has empty interior by varying the fourth slope. Baire supplies both properties. Rotation preserves the projective cross-ratio, so the corresponding ray directions have global exact convex uniqueness by [Gardner–McMullen, Theorem 4](https://doi.org/10.1112/jlms/s2-21.1.171). In the mirror construction take j=q and s=c q^{−2} for fixed sufficiently small c>0. The bodies are uniformly curved and C²-close to the disk, Hausdorff distance is 2c q^{−2}, and the maximum L¹ discrepancy is at most 8πc q^{−2−k}. Choose k with β(2+k)>2 to contradict any uniform β-Hölder bound.

## Boundary and checks

Gardner's update reports exact equal-profile estimates with at least three views; this note treats a common-origin restricted class and a specified L¹ noise norm. The near-resonance obstruction is for some fixed menus, not all carefully chosen menus. The earlier [three-view ellipse result](../2026-12-10-dot-tomography-observability/Carry-Forward.md) treats a different model: generic ellipses do not have finite radial Fourier series. Chebyshev/Fourier and cross-ratio ingredients are standard; no priority is claimed. Independent finite replay checked 220 derivative entries up to degree 10 and 26 nonlinear mirror moment equalities up to order 12; neither the continuum argument nor curvature was Lean checked.
