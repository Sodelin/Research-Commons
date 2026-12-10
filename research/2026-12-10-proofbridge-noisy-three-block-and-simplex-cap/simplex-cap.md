# Simplex-capped competitors have sharp square-root rate on every block

For the \(d\) calibrated simplex rays, normalized moments through degree three identify any positive-volume **simplex** competitor up to the partition alternatives at sharp Hausdorff rate \(O(\sqrt\delta)\), including all proper degenerate branches. No volume floor, angular density assumption, or additional support measurement is needed. In fact every calibrated high support differs from one by only \(O(\delta)\). This is specifically the cap \(d+1\), not the earlier local \(d+2\) result.

Work in the calibrated affine coordinates of the reference \(S=\operatorname{conv}(0,e_1,\ldots,e_d)\). On one measured ray let \(a_0,\ldots,a_d\) be the competitor simplex vertex heights. Uniform barycentric integration gives
\[
\mathbb E X^k=\frac{k!}{(d+1)(d+2)\cdots(d+k)}\,h_k(a_0,\ldots,a_d),
\]
with \(h_k\) the complete homogeneous symmetric polynomial. The reference height multiset is \((1,0,\ldots,0)\), so \(h_k=1\); hence the first three \(h_k\) are \(1+O_d(\delta)\). Newton's triangular conversion
\[
p_1=h_1,\qquad p_2=2h_2-h_1^2,\qquad
p_3=3h_3-3h_1h_2+h_1^3
\]
gives the same for the power sums \(p_k=\sum_{l=0}^d a_l^k\).

Put \(b=\max_l a_l\). Since \(a_l^3\le b\,a_l^2\) for every real height, \(p_3\le b p_2\); and \(b^2\le p_2\). Therefore \(b=1+O_d(\delta)\), and the sum of squares of every other vertex height is \(p_2-b^2=O_d(\delta)\). For small residual there is precisely one high vertex in each ray and all its other vertex heights are \(O_d(\sqrt\delta)\).

Group the coordinate indices by which of the \(d+1\) vertices is their high vertex. Then every high vertex is \(O_d(\sqrt\delta)\) from its block indicator. There is at least one remaining all-low vertex, since there are only \(d\) measured coordinates and \(d+1\) vertices. Every such vertex is \(O_d(\sqrt\delta)\) from the origin. Taking convex hulls proves the global-small-residual claim, with the usual unique branch for small error. The proof did not assume the vertices stay apart in physical space.

The square-root exponent is sharp on every branch even when all highs are exact. For each branch with at least two blocks, use the exact-high affine simplex family from the [affine simplex example](lower-examples.md#representative-sum-excess): one representative row \(X_i=\lambda_i+s(\lambda_j-\lambda_0)\) for distinct representative indices, others unchanged, nonrepresentative rows \(X_q=X_{r(q)}+s^2\lambda_q\). It is a positive-volume simplex, has squared moment order \(\delta\asymp s^2\), and at source \(e_j\) its representative sum is \(1+s\), giving distance at least \(c s\). For the single block, the [single-block affine simplex example](lower-examples.md#single-block-affine-simplex) gives an order-\(s\) copy-coordinate difference at residual \(\Theta(s^2)\), and all highs exact.
