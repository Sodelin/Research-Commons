# Exact connectivity criterion for generic normalized simplex tomography

Fix a finite menu of actual projection normals in \(\mathbb R^d\), \(d\ge2\). Among positive-volume \(d\)-simplices every reference in an open dense full-measure subset is globally determined by this menu's full probability-normalized profiles **if and only if** the following basis-connectivity requirement holds. First the normals must span \(\mathbb R^d\). Choose \(d\) basis normals. For each extra normal express it in this basis and put an edge between any two basis indices occurring with nonzero coefficient in that row's expansion. The resulting graph on \(d\) indices must be connected. The criterion does not depend on which menu basis is chosen, since the equivalent generic data property does not.

When it holds, moments through degree \(d+1\) per chosen normal already suffice, with global-small-residual pointwise Lipschitz estimate at each generic reference and no competitor volume floor. The exact criterion concerns the generic class; special calibrated simplex references need only \(d\) rays with tied levels.

## 1. All simplex profile information is an unordered vertex-level list

Write \(n=d+1\). For a simplex projection with vertex levels \(a_1,\ldots,a_n\), the law is the affine combination \(a\cdot U\) under uniform simplex barycentrics; hence all its moments and law depend only on the multiset. Conversely normalized moments through order \(n\) recover \(h_1(a),\ldots,h_n(a)\) by \(\mathbb E X^k=\binom{n+k-1}{k}^{-1}h_k(a)\). The triangular reciprocal recurrence then recovers the monic root polynomial, and hence the multiset (with multiplicity). This applies even to degenerate affine images of a simplex in a limiting calculation.

Once the basis-normal projected values are distinct (a generic condition), candidates matching their profiles are described by independently permuting the \(n\) vertex levels in each row, modulo one common relabeling. Use the basis as the actual coordinate chart and let \(x_{j,i}\) be the \(i\)-th vertex level in coordinate \(j\). A candidate has coordinates \(x_{j,\pi_j(i)}\).

## 2. Identity versus exceptional equations

An extra normal row \(\lambda=(\lambda_1,\ldots,\lambda_d)\) matches if there is a permutation \(\sigma\) of its \(n\) projected values such that for all \(i\)
\[
\sum_{j=1}^d \lambda_j x_{j,\pi_j(i)}
 =\sum_{j=1}^d \lambda_j x_{j,\sigma(i)} .
\]
The individual entries \(x_{j,i}\) are independent coordinates on the open space of labeled simplex vertices. These equations are identically true exactly when \(\pi_j=\sigma\) for every \(j\) in that row's support. Otherwise at least one is a nonzero linear equation in those independent variables. There are finitely many permutation choices and rows, so outside a finite union of proper linear exceptional sets, matching is equivalent to equality of the basis permutations within the support of each extra row. The graph is exactly the transitive closure of these equality requirements.

If connected all permutations agree, so the candidate is merely a relabeling. If disconnected choose different permutations on distinct components, giving a wrong candidate which matches every full profile. Generically it is a positive-volume simplex: rowwise reordering is an invertible linear operation of the full coordinate array, so its affine-independence determinant is a nonzero polynomial. It differs from the original set outside the basis-coordinate tie sets because different permutations cannot be one common relabeling. If the normals fail to span, an invertible stretch in the common nullspace preserves all laws as usual.

This proves the criterion. In particular \(d\) independent generic rows alone fail at generic references, while \(d+1\) rows suffice generically exactly when the extra row has all basis coefficients nonzero. More rays with sparse supports need only connect the incidence graph, not include a single all-supported extra row.

## 3. Noise without a volume floor

At a reference with distinct basis projected levels, the first \(n\) normalized moments in each basis normal recover its projected root polynomial with coefficient error \(O(\delta)\). All reference roots are simple, so the competitor's sorted level list is \(O(\delta)\)-close. Consequently its vertex set lies \(O(\delta)\)-close to one of the finitely many reference pairing arrays, even if that array is degenerate. The same elementary Dirichlet moment formula applies to these arrays. At a generic reference all wrong pairings fail at least one extra row's profile, hence also fail a row moment of degree at most \(n\), by the identity argument. Their finite positive gaps rule all out for sufficiently small residual. The only remaining pairing is the reference, which proves the global-small-residual Lipschitz bound with no need to exclude degeneration separately. Near the reference the matching order stays fixed; the simple-root maps then also give local pairwise Lipschitz.

No optimal moment degree claim is made for the connected menu; the sharp result here is the direction/support criterion and a uniform finite degree sufficient for the complete-profile implication.
