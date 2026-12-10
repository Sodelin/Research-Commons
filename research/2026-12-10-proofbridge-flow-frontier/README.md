# Five consecutive offsets: shortest-cycle slopes for every profile

Nolan Downard and Dot, December 10, 2026. This note extends the [five-offset sweep and unit-return construction](https://github.com/Sodelin/Research-Commons/blob/bff97d0cae8a99aa6974b3bd4948c375fff182ee/research/2026-12-10-proofbridge-exact-views/README.md). This is a scoped hand proof with exact graph replay and Lean finite certificates, not a new theorem about Gardner's full problems.

## Uniform additive accuracy by a 168-edge linear program

Use the previous alternating bipartite simple-cycle convention for offsets 0,1,2,3,4. A profile is balanced if its signed offset counts sum to zero and the offset-weighted sum is zero. Represent it by z=(p0,p3,p4), which determines the other coordinates over the integers. Write N(z) for minimum selected rows, half the minimum edge length.

Use the 48 nonempty states of the previous sweep (excluding initial and terminal), and all 168 continuing transitions between them. A transition has nonnegative cost c=1 for a selected row and 0 for a skipped one, and displacement d given by its signed contributions to (p0,p3,p4). Define H(z) by minimizing sum(c_e f_e) over nonnegative real edge flows f satisfying flow conservation and sum(d_e f_e)=z. Then, uniformly over all integer z,

**|N(z)−H(z)| ≤ 3000. In particular N(mz)/m → H(z) for every integer z.**

The statement concerns uniform additive error in selected rows, not exact minimum lengths. H is a rational polyhedral, positively homogeneous, subadditive function; its value for any prescribed rational target is a finite LP. This graph is specific to the five consecutive offsets.

**Proof.** Exact replay gives paths from hub 6 to all 48 states in at most 5 transitions and back in at most 6. The previous six unit loops give both signs of each coordinate at cost at most 7 per unit; this makes H finite everywhere and gives H(z) ≤ 7 times the L1 norm. Each transition has displacement L1 norm at most 2.

For the lower bound, remove continuing closed subwalks from any accepted word until its continuing path is simple, leaving the terminal edge in place. The removed subwalks form a feasible nonnegative circulation for their displacement, costing at most the word's row count. The residue uses at most 49 transitions including its terminal edge, and has displacement L1 norm at most 98. Subadditivity gives H(z) ≤ N(z)+686.

For the upper bound, decompose a feasible circulation into nonnegative multiples of directed simple circuits. In the finite LP indexed by such circuits, an optimal solution exists and can be chosen with at most three positive coefficients: at an optimum, a linear dependence among more than three displacement columns permits a small perturbation both ways, so along it the cost is zero; move until a positive coefficient hits zero. Round each chosen multiple down, leaving missing displacement L1 norm at most 3×96 (each circuit has at most 48 transitions). Enter hub 6 via the previous neutral entry/exit word; for each chosen circuit walk from the hub to its start, repeat it, and return to the hub. The up to 33 connecting transitions contribute L1 displacement at most 66 and row cost at most 33. Correct the remaining integer discrepancy by the six unit loops. Together with the three selected entry/exit rows this costs at most H(z)+33+3+7×(288+66) ≤ H(z)+3000. The resulting continuing walk followed by its terminal edge is an accepted single simple cycle by the previous sweep correspondence. Homogeneity gives the limit. For background on cycle polytopes of finite-type shifts see [Ziemian](https://pldml.icm.edu.pl/pldml/element/bwmeta1.element.bwnjournal-article-fmv146i2p189bwm); the bounded correction here uses the checked hub and integer unit loops in this specific graph.

### An exact fractional slope

At z=(-2,-1,0), i.e. p=(-2,3,0,-1,0), H(z)=11/2 selected rows. Eleven displayed unit edges of [FlowCertificate.lean](FlowCertificate.lean) balance at each vertex, have displacement (-4,-2,0), and cost 11. Taking half of that flow is a primal witness. The displayed integer heights obey height(v)−height(u)+(-6,1,4)·d_e ≤ 2c_e on every internal edge; summing with the flow cancels the heights and gives 2H(z) ≥ 11. Consequently the minimum edge count along m times this profile is 11m+O(1); the count is still even for every finite m. The example does not assert an exact offset or period.

## Tomography lanes: scoped carry-forwards

**Gardner 1.5, linearized three-view conditioning.** For disk radial first variation, use normals 0,a,b. If the torus distance of j(a,b)/π to zero is at least c j^(-τ), then for 1≤j≤N the sample points and zero are pairwise separated by δ=c N^(-τ). Indeed differences of indices lie in this same bound. Torus packing then puts at most C(1+r/δ)^2 points at distance r from zero, so in ascending order the kth distance is at least c' δ√k. Using the same bounded Chebyshev tests as the previous two-view result, the cosine coefficient at mode j is O(ε) and the sine coefficient O(ε/dist(j(a,b)/π,0)); use whichever nonzero-angle normal gives the larger sine. Here ε is the largest L1 norm of the three profile derivatives. Parseval and the Sobolev tail therefore give, for every N≥2,

||f||₂ ≤ C ε N^τ √log(1+N) + C M N^(-s),  ||f||_(H^s) ≤ M.

For almost every (a,b), each fixed τ>1/2 gives such a c>0: a torus ball of radius j^(-τ) has measure O(j^(-2τ)), multiplication by j preserves normalized Haar measure, and the first Borel–Cantelli lemma plus exclusion of exact zero gives c. This is about linearization and a joint condition on the angles, not uniform nonlinear stability for unknown convex pairs. See [Gardner's status update](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6).

**Gardner 2.8, dual diagnostic for a single target.** Fix a bounded window W, a binary target k=1_K, and finitely many directions. Allow competitors 0≤ρ≤1 in the window. Let M be the maximum of ||k−ρ||₁ over exact equal profiles. A quantitative ridge-function test for M is the infimum, over sums g(x)=Σ_i g_i(n_i·x) of bounded measurable univariate tests, of

∫_K (1−g)_+ + ∫_(W\K) (1+g)_+.

Each ridge sum tests only the measured profiles, so the displayed loss bounds the maximal discrepancy; for noisy profiles add the following error term to the displayed loss: Σ_i ||g_i||∞ ||X_i(k−ρ)||₁. For reverse inequality in the exact case, let A>M. The cube of competitors is weak-* compact, and the discrepancy on it is the continuous linear function D(ρ)=∫(2k−1)(k−ρ). Compactness of the slice D≥A yields finitely many bounded univariate tests whose residuals cannot all vanish on that slice. In those finite residual coordinates, separate (0,A) strictly from the closed convex hypograph consisting of (residual(ρ), t) with t≤D(ρ). The coefficient on t is nonnegative by downward closure, and strictly positive because the hypograph contains (0,0). Normalize it to one. The other coefficients supply a ridge sum for which sup over the cube of D−∫g(k−ρ) is less than A. Pointwise maximization gives exactly the displayed loss. This is a bounded-window convex-duality diagnostic, not a priority claim or a construction of a gray companion. Compare the much more general uniqueness framework of [Kemperman](https://msp.org/pjm/1991/148-2/pjm-v148-n2-p06-s.pdf). To advance the open problem, either build a positive-discrepancy witness or prove vanishing loss for a nontrivial new target class.

## Reproduction and scope audit

- Run node verify.js to regenerate sweep counts, check both hub reachability radii, and check the exact scaled primal and dual.
- Run lean FlowCertificate.lean with Lean 4.19.0 (6caaee842e94). Both paths_check and exact_fractional_witness passed with no axioms; file SHA-256 ed02bb7ed4f958022707a9b9c4f1c2f0d2e097fac77b5181d8df73cd87b69743.
- Lean checks the supplied finite graph certificates, not the sweep correspondence, continuous LP argument, or either analytic section. No absolute novelty claim. The next discrete gap is the bounded intercept/error, not the growth rate.
