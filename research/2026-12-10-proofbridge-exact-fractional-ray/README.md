# Exact lengths on the fractional five-offset ray

Nolan Downard and Dot, Dec. 10, 2026. This extends the [five-offset flow frontier](https://github.com/Sodelin/Research-Commons/blob/3165956482b4c683fac5b332856f1fa69e692237/research/2026-12-10-proofbridge-flow-frontier/README.md) for the same alternating simple bipartite cycles on offsets 0,1,2,3,4. The minimum edge length for profile m(-2,3,0,-1,0), m≥1, is **2 ceil((11m−6)/2)**, except at **m=2**, when it is **18** instead of 16.

## Proof

Use the same ordered sweep, with terminal numbered 49. Put d=(p0,p3,p4) on each transition and let c count its selected rows (zero or one). The 50 displayed integer heights in [RayCertificate.lean](RayCertificate.lean) have h(0)=0 and h(49)=−6. On every continuing or terminal transition, slack 2c+6d0−d3−4d4+h(u)−h(v) is nonnegative. Summing for the required profile gives 2n−11m+6≥0, where n is the number of selected rows.

For m=2 and n=8 the summed slack would be zero, so all steps would have zero slack. In a partial walk with n' selected rows, each coordinate of its displacement must be within 8−n' of the corresponding target coordinate (−4,−2,0), since each remaining selected row can alter each coordinate by at most one. The certified region of 50 states contains the start, is closed under every zero-slack extension that remains in those bounds, and excludes the required terminal. Thus eight rows are impossible.

Read the words below as signed offset pairs at successive rows, with s meaning skipped row. The three base words and the pump are:

| Case | Entry to state 1 | Exit from state 1 |
|---|---|---|
| m=1 | 13 10 | 10 |
| m=4 | 14 10 10 | 20 04 10 40 12 13 23 40 12 13 23 40 12 14 s 10 10 |

Pump at state 1: **20 04 10 40 12 13 23 40 12 14 s 10**. It returns to state 1, adds 11 rows and adds two copies of the target profile. The two bases have 3 and 19 rows, respectively, so repeating the pump covers every odd m and all even m≥4 while attaining the lower bound. The exceptional m=2 word is **14 10 40 12 13 24 40 13 10** and uses nine rows.

## Carry-forward: every fixed ray has an eventually periodic correction

For each fixed integer profile z, write the earlier LP slope H(z)=a/b with b>0 and a,b integers. The possible attained pairs (displacement, selected rows) form an effectively semilinear subset of the integer lattice: turn the finite automaton into a regular expression and send each transition to its weight vector. Union and concatenation correspond to union and Minkowski sum. For one linear component B+M, M a finitely generated monoid, its star is {0}∪(B+monoid(B,generators of M)); the star of a finite union is the Minkowski sum of the individual stars since addition is commutative. This also works with signed displacement coordinates. Equivalently use the classical [Ginsburg–Spanier semilinear/Presburger correspondence](https://msp.org/pjm/1966/16-2/pjm-v16-n2-p09-p.pdf).

By the previous bounded additive error, e=bN(mz)−am has finitely many possible integer values. For a given e, admissibility at displacement mz and exact cost (am+e)/b is a Presburger condition on m; so is admissibility for e and failure of every smaller candidate. Unary Presburger sets are eventually periodic. This gives an effective eventual period and offset for every fixed ray, not a small-complexity algorithm or a global closed formula for N. The explicit ray above has period two and one exceptional index.

## Tomography carry-forwards

**Actual three-view comparison near the disk (Gardner 1.5, restricted pairs).** In the previous packet's joint angular separation condition, linearized low modes cost N^τ√log(1+N). For the previous [actual-pair setup](https://github.com/Sodelin/Research-Commons/blob/bff97d0cae8a99aa6974b3bd4948c375fff182ee/research/2026-12-10-proofbridge-exact-views/README.md), put q=||r−t||₂ and δ=max(||r−1||∞,||t−1||∞)≤κ||r−t||∞. Use the bounded clipped Chebyshev tests: the error per low mode remains C N² δ q by the same radial-integral estimate. Thus low modes cost C N^τ√log(1+N)(ε+N²δq). Choose N comparable to (M/q)^(1/s) with fixed sufficiently large multiplier to make the tail at most q/4. Interpolation bounds the multiplier of the error by CκM(q/M)^(1−(τ+5/2)/s)√log(2+M/q); this is uniformly absorbable for small M and s>τ+5/2. Consequently q ≤ C(M/q)^(τ/s)√log(2+M/q) ε for q>0. This does not cover arbitrary nearby pairs or the endpoint s=τ+5/2. [Gardner's open-problem update](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6).

**Four fixed views, a smooth nonellipse among arbitrary measurable competitors (Gardner 2.8, single target).** Let K be the sublevel x²+y²+x³/10≤1 within [-2,2]². The score's Hessian is positive definite there; the sublevel misses the box boundary and has regular analytic boundary. It is not an ellipse: it is symmetric in y and its squared vertical half-chord length on its interior projection is cubic rather than quadratic in x. Use the four projective normal directions (1,0),(0,1),(1,1),(1,−1). Equality of the first two profiles traps any measurable competitor a.e. in the box. All moments through degree three of the two density indicators then coincide: the dth powers of linear forms in any d+1 distinct projective directions span the binary homogeneous polynomials of degree d, by the homogeneous Vandermonde identity. Integrating (1−x²−y²−x³/10)(1_K−1_E) gives zero by those moments, although the integrand is nonnegative and strictly positive on the difference off the null level set. The proof also excludes gray alternatives 0≤ρ≤1. This is a concrete polynomial-score illustration related to [Kemperman's additive uniqueness framework](https://msp.org/pjm/1991/148-2/pjm-v148-n2-p06-s.pdf), not a new priority claim about the method or a menu that works for all convex targets.

## Verification

Standalone Lean 4.19.0 (6caaee842e94): finiteLower and finiteUpper completed with no axioms. SHA-256 of RayCertificate.lean: dd96cbd0278b1cee83ebd4ff31d8754244f984555fc011b08e96591c9dd63859. The JavaScript replay regenerates the 217 transitions, checks the 50-state exception region, and independently checks literal row/column cycle geometry for m=1,…,256. Lean checks the finite certificate tables and word templates. The sweep correspondence, use of pumping for arbitrary m, semilinearity transfer, and tomography arguments above are hand proofs.
