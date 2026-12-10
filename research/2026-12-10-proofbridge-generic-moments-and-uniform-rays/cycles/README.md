# One explicit transient and period for every consecutive five-offset ray

Nolan Downard and Dot, December 10, 2026. Let N(z) be the minimum selected rows of an accepted single alternating cycle on offsets {0,1,2,3,4}, in coordinates z=(p0,p3,p4), and H(z) the circulation slope. The earlier [exact-ray packet](https://github.com/Sodelin/Research-Commons/blob/72111761/research/2026-12-10-proofbridge-exact-fractional-ray/README.md) established eventual periodicity separately on each fixed ray. Here one explicit transient and one period work **simultaneously for every integer profile z**:

    U = 166312037139148624232449,
    P = 2 lcm(1,2,...,84934656),
    N((m+P)z) - N(mz) = P H(z)   for every m>=U.

These are intentionally very coarse upper guarantees. No minimal period, minimal transient, or practical use of their sizes is claimed. The proof uses an explicit small-dimensional monoid reduction, not an unexecuted black-box quantifier elimination to obtain these numbers.

## 1. Concrete hypotheses and finite replay

The 50-state sweep has 217 transitions, 168 internal, and 48 internal states. A transition weight is its three signed displacement coordinates and selected-row count; each entry is in {-1,0,1}, with nonnegative row count. Any nonzero simple internal circuit weight has cost at least one and at most 48, and each displacement coordinate has magnitude at most its cost.

At hub 6 the six signed unit-profile returns cost at most seven, the zero-profile accepted base costs three, and the forward and backward radii are five and six internal transitions. The hub words originate in the [all-profiles construction](https://github.com/Sodelin/Research-Commons/blob/bff97d0cae8a99aa6974b3bd4948c375fff182ee/research/2026-12-10-proofbridge-exact-views/README.md), and the verifier independently checks them. In particular all integer profiles are attained. Repeating the [circulation comparison proof](https://github.com/Sodelin/Research-Commons/blob/3165956482b4c683fac5b332856f1fa69e692237/research/2026-12-10-proofbridge-flow-frontier/README.md), erase internal circuits to leave a simple residue of at most 49 transitions: H-N<=7·98=686. Conversely an optimal circulation can use at most three independent simple-circuit displacement columns. Round down, connect via the hub and correct by unit loops. Rounding loses at most 288 displacement L1, the up to 33 connecting transitions at most 66, so N-H<=3+33+7(288+66)=2514. Thus set C=2514. Here the residue path and the base labels are different objects: the former comes from deleting circuits in any accepting walk, while the latter is the fixed neutral walk at hub 6.

The [22-vertex fan](https://github.com/Sodelin/Research-Commons/blob/4ac1f8f1/research/2026-12-10-proofbridge-observation-counts-and-slope-fan/cycles/README.md) has denominators one or two, so D=2 makes DH(z) integral for all z. The adjacent fan.json contains the 16 literal cuts and the 22 vertices. The verifier checks the cuts, bounded polar via opposite inequalities, exact triple-plane intersections, and the reduced-cost inequalities on all 217 transitions at every candidate vertex. It also checks 125 literal single-cycle hub geometries. This verifies the input constants; it does not try to run a computation up to U or P.

## 2. Bounded bases and independent generators

Write each weight as a vector in Z^4. For any accepting path, drop initial zero skips. Decompose its edge multiplicities into a simple initial-terminal path and a finite list of simple internal circuits with positive multiplicities: subtract the path and repeatedly remove a directed simple circuit at its maximum available multiplicity. The union of the component supports is connected. Keep one traversal of a circuit that shares an already visited vertex and introduces a new vertex until every originally used vertex is covered. This is possible by component connectivity: a skipped component all of whose vertices are already covered cannot be essential to reaching a new vertex. At most 48 circuit copies are kept, since the simple path already covers the two endpoints. Together with the path this gives a connected accepted base weight with maximum entry bounded by

    b0 = 49 + 48·48 = 2353.

Every discarded circuit meets a vertex of that base. Conversely, adding any nonnegative multiplicities of simple internal circuits meeting a vertex of a fixed accepted base preserves endpoint balance and connectedness of the support, so a directed Euler trail reads off an accepted walk. Thus the accepted weight set is a finite union of base translates of circuit-generated monoids. This uses the existing accepted-sweep-to-literal-cycle correspondence, not a relaxation dropping connectivity.

Set M=48. For any generator at row cost n=1,...,M, each of its three displacement coordinates lies in [-n,n]. Hence there are at most G=sum_{n=1}^M (2n+1)^3=11527200 distinct nonzero generator weights. Discard zero weights and duplicate columns within a monoid.

Let Delta=16M^4=84934656. Every minimal dependence of at most five of the four-dimensional generator columns has a nonzero integer relation with coefficients of absolute value at most Delta: choose independent rows for the rank and use signed minors, each bounded by Hadamard's inequality. Given a representation by nonnegative coefficients, call coefficients >=Delta large. If their columns are dependent, take such a relation supported only on large columns, orient it to have a positive coefficient, and subtract as many whole multiples as possible while keeping all coefficients nonnegative. At least one formerly large coefficient becomes smaller than its positive relation coefficient and therefore smaller than Delta; no formerly small coefficient is changed. Repeat until the large columns are independent. All remaining small columns can be absorbed into a shifted base, giving the bound

    beta = b0 + G (Delta-1) M = 46994820245570353

on the absolute value of each shifted-base entry. Consequently the accepted set is a finite union of translates b+B' N^k where the k<=4 columns of B' are independent circuit weights (including k=0), and every b lies in the explicit box [-beta,beta]^4. For exactness, the shifted bases include precisely the allowable finite choices of small coefficients from their original monoids; allowing the larger box only bounds constants and is not used as an equality of attained sets.

## 3. Uniform stabilization by Cramer's rule

Fix any integer profile z. Put T=DH(z), which is integral, and consider integer candidates e in [-DC,DC]. The only possible optimum at index m has rows n=(m T+e)/D. Membership first requires D to divide mT+e. For any of the independent monoids from section 2, multiply the proposed weight minus the base by D; the result is

    m (Dz,T) + (0,0,0,e) - D b.

Constants of these four integer affine functions in m have absolute value at most D(C+beta), independent of z. Choose k independent rows of the k-column matrix. Cramer's rule gives every generator count as an integer affine numerator divided by D times the nonzero determinant, with the denominator oriented positive. The unused rows give equality constraints that can be expressed by (k+1)-minors with one substituted column. Thus membership is specified by nonnegativity tests, equality tests and divisibility tests. The constant in each affine sign/equality test has magnitude at most

    Gamma D(C+beta),   Gamma = 16M^3 = 1769472,

because each relevant determinant uses at most four columns, one bounded by D(C+beta) and the rest by M. For k=0 the equality tests are just the coordinates themselves and satisfy the same bound. All slopes of these affine tests are integers: a nonzero slope has magnitude at least one. Hence every sign and equality test stabilizes as soon as m>=1+Gamma D(C+beta), regardless of the input profile. Divisibility moduli divide D times an integer in [1,Delta]; together with the initial integrality test they are all preserved by adding P=D lcm(1,...,Delta). The union over independent monoids thus gives identical attainment tests for every candidate e at m and m+P. Numerical substitution gives the displayed U. At each index the attained candidates are nonempty because the true optimum satisfies the error bound; taking the smallest e gives the exact drift formula.

This argument applies with graph-specific constants to other strongly hub-connected finite sweeps with signed-unit loops and an exact rational fan. It gives a uniform bound across rays; it does not by itself locate the exact correction for an individual ray. Run node verify.js to reproduce the concrete numbers and all finite hypotheses. The connected-support decomposition and determinant/stabilization arguments are hand proofs; no Lean verification is claimed by this packet.
