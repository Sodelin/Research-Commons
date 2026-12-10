# Degree-sharp and row-sparse generic simplex ray menus

For a reference generic among oriented \(d\)-simplices, \(d\ge2\), and a spanning menu of normals, the companion basis-connectivity theorem can be implemented with only **one second moment per extra ray**. Measure all normalized moments of degrees \(1,\ldots,d+1\) in any \(d\) independent basis normals. In every additional normal used to connect the basis-support graph, measure only its normalized second moment. This suffices generically for global identification, with the same area-floor-free global-small-residual Lipschitz guarantee.

In particular the minimal generic \(d+1\)-direction menu uses \(d(d+1)+1\) scalar rows in this construction (basis rows plus one extra variance from a full-support normal). Over choices of \(d+1\) directions, or within any connected menu of that size, the exact maximum-degree threshold for generic recovery is \(d+1\): even complete degree-\(d\) normalized rows in those \(d+1\) directions cannot yield generic local uniqueness. The scalar-row optimality of \(d(d+1)+1\) is not asserted.

## Quadratic extra rows

In basis coordinates, the first \(d\) complete moment batches recover the unordered vertex-level lists. Let \(x_{j,i}\) be the actual array and \(\pi_j\) the row permutations for an alias candidate. For an extra normal coordinate \(\lambda\cdot x\), the second moment under uniform simplex barycentrics is proportional to
\[
\sum_i(\lambda\cdot x_i)^2+\left(\sum_i\lambda\cdot x_i\right)^2 .
\]
Every row's multiset, hence both the squared-sum term and the diagonal terms, are unchanged by the permutations. The remaining difference is a nonzero fixed factor times
\[
\sum_{j<k}\lambda_j\lambda_k
\left[\sum_i x_{j,\pi_j(i)}x_{k,\pi_k(i)}-\sum_i x_{j,i}x_{k,i}\right].
\]
Distinct row pairs use disjoint monomial types in the independent level coordinates. For any pair with \(\lambda_j\lambda_k\ne0\), its bracket is identically zero iff \(\pi_j=\pi_k\): relabel one row and compare the resulting permutation matrix to the identity. Thus the extra quadratic equality is an identity precisely when permutations are equal inside its support. All other equality cases lie in finitely many proper quadratic zero sets. The same connectivity argument and the same finite pairing moment-gap Lipschitz proof go through using just these variance rows.

## Degree cutoff with the minimal generic ray count

The open vertex-coordinate dimension is \(d(d+1)\). A menu of \(d+1\) normals measured through degree \(d\) has at most \(d(d+1)-1\) independent real normalized rows: the degree-one rows give at most \(d\) entries, and degrees \(2,\ldots,d\) at most \((d-1)(d+1)\); the normalized degree zero is always one. In a labeled local vertex chart the map is polynomial in the vertex coordinates via simplex barycentrics. On the open dense maximal-rank set its rank is constant, at most this bound. The constant rank theorem supplies a positive-dimensional local fiber there. Thus no generic local identification at degree \(d\) with just \(d+1\) rays, and the sufficient degree \(d+1\) above is sharp at that ray count.

This contrasts with the specially calibrated facet-normal reference menu, where the exact positive skew extremum makes only degree three necessary despite only \(d\) actual directions.
