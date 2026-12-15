# Retagging, polynomial cell budgets, and exact normal forms

## Analysis

`FlexibleMeshBudget1725` removes another named requirement from the mesh proof: the legal target tag does not have to equal the image of the chosen source tag. It can be any legal tag *in the mapped cell* that supplies an ordinate meeting the two-sided cell error. The proof still gives actual finite meshes, accumulates the error by width, and recovers the exact integral at cofinally fine ranks. It also allows a target graph to be replaced whenever the new graph supplies the same ordinate somewhere within that cell. `FlexibleChartIntegral1725` carries this result to represented endpoints in either direction, without choosing orientation.

The improvement is strict. `FlexibleTagStrictness1725` gives an identity-chart case where every positive source rank has a cell whose admitted tag has no exact legal image, yet choosing a different legal tag makes the integrals agree. `CubeRetaggedIntegral1725` verifies a nonlinear example: the dense target graph admits no rational cubed tags at all, so its direct tagged cube pullback has no source mesh. But the independently specified source graph with ordinate (3t^2) integrates and agrees exactly with its target. The proof changes tags **inside each mapped cell** while keeping the same target ordinate. It does not conjure legal values for the original direct pullback or remove the cell-error conditions.

`PolynomialWidth1725` constructs executable finite polynomial secants and derivatives on [0,1], allowing both positive and negative rational coefficients. The exact increment and diagonal identities are checked. Summing the per-monomial bounds gives a computable cell error, quadratically small in the width; target integrability supplies the amplitude. With a supplied monotone chart and local adequate support, the actual rational substitution follows.

## Arithmetic

`MasonExpressionNF1725` compiles an arbitrary finite GCD/LCM expression tree into executable DNF or CNF. Every coefficient is preserved; signed atoms are interpreted as positive associates and zero/unit are preserved. `MasonExpressionNFFixture1725` proves exact unpruned clause sizes and verifies a signed example whose two different normal forms evaluate to the same row. The theorem does not assert minimality or uniqueness of its clause lists.

`MasonSharpPullback1725` verifies the actual polynomial Mason checker for every positive-degree integer polynomial F in ((F^2,-(F-1)^2,2F-1)). Its exact sparse support degree is the sum of the radical degrees read from F, F−1 and 2F−1. If the last two are squarefree, the inequality is one unit from equality exactly when the support degree of F is one. `MasonSharpLinearPullback1725` gets the sharp family for every (F=(aX+b)^n), (a
e0), (nge1), including negative slopes and nonunit coefficients. This is a polynomial result only.

`PolynomialChartSubstitution1725` proves the rational converse and exact rooted represented directed substitution for these finite polynomials when an independently valid cofinal chart is supplied. Apart from target integrability and the local legal-preimage condition, it needs no extra input amplitude, derivative modulus, or endpoint order certificate. A supplied chart is still a real premise.

`MasonSharpDefect1725` removes the squarefreeness premise from the sharpness criterion: the exact gap is one iff the radical degree of F equals one plus the two repeated-degree losses of F−1 and 2F−1. Each loss is derived from its actual quotient degree and is nonnegative.

Lean 4.19.0, commit `6caaee842e94`. Eleven independently rebuilt sources exited 0; 30 of 52 explicit probes have no listed axioms, and 22 list only `propext`.
