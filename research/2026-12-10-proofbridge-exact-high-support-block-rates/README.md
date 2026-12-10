# Sharp block recovery with exact high supports

Take a fixed proper partition-block branch of the calibrated simplex inverse problem, with \(2\le m<d\) blocks, and a chosen representative in each block. Keep the old moment measurements of orders 1, 2, and 3 and add the information that the actual highs of these \(m\) representative coordinates are exactly one. For an arbitrary full-dimensional convex competitor on this branch, the sharp Hausdorff error is \(O(\delta^{1/(m+1)})\), and the sharp outer-only error is \(O(\sqrt{\delta})\). The sharp lower examples can keep all \(d\) actual highs exactly one. No vertex-count cap or volume floor is required.

- [Projective section proof](exact-high-main.md) of the outer bound, using exact containment and section-volume estimates.
- [Actual apex and all-low vertex recovery](exact-high-apex-origin.md), which completes the other Hausdorff direction.
- [Explicit matching lower examples](matching-lower.md).

The [earlier cap-free package](https://github.com/Sodelin/Research-Commons/tree/7146d93a078de4addfde4e4ebee96665addc0db9/research/2026-12-10-proofbridge-sharp-simplex-blocks-and-sixth-moment) gives the calibrated coordinate conventions, marginal tangent fit, within-block estimate, and unconditional branch rates. This packet uses exact highs, not noisy high measurements; the projective-fiber proof here has positive fiber dimension and makes no claim on the full-dimensional reference branch. Proofs were independently reviewed by hand; not Lean formalized.
