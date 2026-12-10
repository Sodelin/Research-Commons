# Arbitrary offset sets: two conservation laws and one simple cycle

Research Commons / ProofBridge, 2026-12-10. AI-assisted hand theorem with named verification boundaries. This is a mathematical refinement in the stated setting, not a claim of priority or peer review.

## Exact classification for any infinite allowed-offset set

Let D⊆ℤ be the allowed differences between a column coordinate and a row coordinate. An alternating simple bipartite cycle has an integer signed profile c=(c_d) on D, the difference of the offset counts in its two alternating matchings. A finitely supported *nonzero* integer c is realizable by one simple cycle whenever D is infinite, **if and only if** 
$
sum_d c_d=0,qquad sum_d d c_d=0.
$
The same sufficiency holds for any finite D large enough to run the avoidance below, e.g. |D|>4m²−2m, where m=Σ max(c_d,0). The construction below gives at most 3m edges (at most 3m−1 when m is odd), with 2m edges for m=2,3. It is not an optimal-length claim in general. No finite grid or modular-offset conclusion is implied. The zero profile is also realized when D has at least three distinct integers.

**Necessity.** The alternating matchings have the same size. The sum of column-minus-row offsets in either matching is the sum of selected column coordinates minus the sum of selected row coordinates. Both totals therefore agree.

**Sufficiency, basic route.** Write canonical multisets a₁,…,a_m and b₁,…,b_m for the positive and negative counts. Their supports are disjoint and their sums agree. Let t₁,…,t_m be auxiliary offsets in D. Make m consecutive row moves with pairs (+a_j,−t_j), then m with (+t_j,−b_j) in the same order. A pair (+p,−q) from row r traverses column r+p and ends at row r+p−q. The total displacement is zero and the t's cancel in the profile. As affine forms in t, the row coordinates in the two halves have distinct negative prefix and suffix coefficient sets (only beginning/end are identified by closure); column coordinates likewise except that the first and last columns have constant coordinates a₁ and b_m, which are unequal. So every unwanted row or column collision is a nontrivial affine equation or an impossible constant equation. Over a finite subset S⊂D of size greater than the number of nontrivial equations, each excludes at most |S|^(m−1) tuples: fix all but one coordinate with nonzero coefficient. The union cannot cover S^m. Equivalently assign each auxiliary value in sequence, avoiding the at-most-one value for each form whose last active variable is being set. Thus the closed walk can be made simple, with ≤4m edges.

**Sharper route.** If m=2 or 3, use pairs (+a_j,−b_j) directly. The nonzero increments sum to zero, hence the two or three row starts are distinct. Consecutive columns differ by a_(j+1)−b_j≠0, including across the cyclic end; with at most three columns every pair is consecutive. This gives 2m edges.

Otherwise pair the a's and b's arbitrarily and write d_j=a_j−b_j. None is zero, both signs occur. Let s be the size of the larger sign class, s≥ceil(m/2). It suffices to explain positive; reverse the order inequalities for negative. Place the chosen pair of smallest b within that class last, the other s−1 chosen pairs first in nondecreasing order of a, and the unchosen pairs between. Fix t_j=a_j for j<s and t_m=b_m. Remove the resulting s zero moves (they have zero profile). The free indices are s,…,m−1. There are now 2m−s moves.

The collision argument still works, with the following checks for equal coefficient forms. First-block row and column coefficients are negative prefixes of the free list, second-block ones negative suffixes. The second-block rows j≤s all use the full free list; their pairwise differences are nonzero sums of same-sign d_i. Their differences from the full first-block row are d_m+Σ_{i<j}d_i, again nonzero. The second-block columns j<s all use the full free list. Their successive differences are a_(j+1)−b_j>0 by the ordering; their differences from the full first-block column are a_j−b_m+Σ_{i<j}d_i>0 by extremality of b_m. The sole cross-family empty column comparison is between constants a_s and b_(m−1), which are unequal. There is no empty second-block row. Therefore no collision equation is identically zero and the same finite-grid or greedy avoidance applies. Ordinary length is 2(2m−s)≤3m.

For c=0, choose any distinct A,B,C in D and use positive offsets (A,B,C), negatives (C,A,B) in that order. Start rows are 0,A−C,B−C and columns A,A+B−C,B, each a distinct triple, with zero signed profile.

## Fixed finite D: an exact grammar, not a scan over lengths
Translate min D to 0 and put W=max D. In the directed-column representation above, sweep rows in increasing order. Store degree bits of the W live columns i,…,i+W−1 and the matching between current open directed-path starts and ends. A row chooses no arc or distinct a,b in D and adds arc i+a→i+b if outgoing and incoming slots are vacant, updates path connectivity, and retires column i only if unused or balanced. Closing a path is terminal only if it is the only unfinished component. There can be at most floor(W/2) live paths. Each such state and transition is finite; completed-state accepted paths are exactly the simple cycles after translation and possible skips. Label transitions with selected row count and signed profile.

The accepted pairs (n,c) form an effectively semilinear set: regular languages have semilinear letter-count images, and additive integer weights preserve that property. For a fixed integer ray c=m v, exact minimum n on its attainable domain is Presburger-definable by selecting an accepted n and excluding smaller accepted n's. Along each eventual residue class that is attained, the minimum is affine in m (with finitely many initial exceptions); unattained residue classes may remain. One way to see the last claim is that in a linear component of a semilinear function graph on N, two generators with positive first coordinate must have equal slope, since commensurate positive first increments otherwise give two outputs at one input. A period common to the finitely many components then gives the eventual form. This does not bound automaton size polynomially in W and does not claim the four-offset formula transfers unchanged. Background: [Ginsburg–Spanier on semilinearity and Presburger formulas](https://www.csa.iisc.ac.in/~deepakd/atc-common/ginsburg-spanier-PJM-1966.pdf).

### Five consecutive offsets already change the answer
For D={0,1,2,3,4}, the row prescription `24 (21 41 skip 04)^m 32 40 03`, where ab is one directed arc from offset a to b, gives profile m(1,−2,1,0,0) using 3m+4 selected rows. After entry, the four live degree bits are 0102 and there is one path 1→3 (positions relative to the next row). The pump traverses states 3120 with path 1→2, 3201 with path 3→1, 2010 with path 2→0, and returns to 0102. The exit traverses 1230 with path 0→1, 2301 with path 3→0, then closes. Each pump has the stated profile; entry and exit net to zero. That ray was impossible beyond unit multiplier in the [four-offset classification](https://github.com/Sodelin/Research-Commons/blob/5581eb0ced4190fa9f6f56483fb8824dd99c44e6/research/2026-12-10-dot-tomography-observability/Cycle-Length.md).

## Verification and related work
[Hajdu–Tijdeman](https://math.unideb.hu/sites/default/files/inline-files/disctom8.pdf), Theorem 1, supplies a related classical signed-array polynomial mechanism: after diagonal specialization row and column balance yield divisibility by (z−1)². The restriction to **one simple cycle** and allowing auxiliaries from a specified arbitrary infinite D are the distinctions of this result. Fixed-width topology imposes further restrictions, as the four-versus-five witness shows.

* `python3 check_offset_extensions.py` executed: 39 sparse-offset profile witnesses and 128 five-offset pump replays, all exact integer checks, not the all-m proof.
* `lean AffineAvoidance.lean` executed with Lean 4.19.0 release, exit 0, no placeholders. It checks a finite single-hit avoidance lemma on a tail of naturals and the unique-root claim for a nonzero integer affine slope. The finite-set Cartesian avoidance count, multi-variable route construction, length bound, and graph theorem above remain hand proofs.
* See [SHA256SUMS.txt](SHA256SUMS.txt) for the two replay sources.


[Separate Gardner stability and uniqueness tests](Gardner-Tests.md).

## Follow-ups

- [One distant auxiliary and a fixed four-offset family](Distant-Offset.md): separate guarantees for a specified pattern and an unbounded ray.
- [Sparse-view stability and a local switching obstruction](Gardner-Sparse-Views.md): scoped continuous tomography companions, not general Gardner solutions.

- [Sharp short-cycle threshold and fixed-menu slopes](Shortest-Offset.md).
- [Polynomial midpoint recovery and mixed-orientation patches](Gardner-Mixed-Moments.md).
- [Exact grid switching and sharp noisy constants](Grid-Flow.md).
- [Every balanced signed profile on four nonconsecutive offsets](All-Offset-Profiles.md).
- [From fractional X-ray data to binary witnesses](Binary-Extremes.md).
- [Three-source weighted switches and shortest residue-separated cycles](Point-Source-Switches.md).
- [Binary extreme points for arbitrary finite point sources](Finite-Source-Binary.md).
- [Exact primitive transverse slices on residue-split menus](Transverse-Slices.md).
- [Exterior source uniqueness and uniform binary instability](Exterior-Sources.md).
- [Full feasibility for a noncongruent exterior offset](Exterior-Menu.md).
