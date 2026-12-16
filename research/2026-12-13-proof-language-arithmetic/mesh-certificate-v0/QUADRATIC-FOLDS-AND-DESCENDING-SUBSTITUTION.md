# Descending and folded quadratic substitution

`QuadraticDescendingIntegral0315.completed` verifies decreasing quadratic change of variables for the actual quotient integral. The output mesh reverses cell order; the signed Jacobian is retained. `.underRate` and `QuadraticAscendingRate0315.underRate` accept a rational separation modulus rather than requiring a nonzero derivative everywhere, permitting a stationary endpoint.

`CompletedQuadraticFold0315.convex` gives a checked **turning** case: split a convex quadratic at its exact rational critical point. The descending and ascending actual mixed-mesh families are independently completed, then added. The sum agrees with the order-free quotient integral between the two image endpoints in a common guarded chart. The source expansion center is the critical point. At the seam, each branch can use a quadratic separation bound, even though the derivative at the seam is zero. `OrderFreeFoldSeams0315.fold` gives zero when the two image endpoints agree. Chart restriction and representation recoding make the glue independent of the raw names of the seam.

This is a two-segment source representation, not yet an equality with a single arbitrary mesh crossing the turn. The two source spans are strictly separated at the seam and the source-center and image-chart hypotheses remain explicit. The analytic predicate is still a guarded regularized quotient, not an arbitrary function. The generic descending push accepts zero-width cells and off-cell tags, with width-weighted error and no rational inverse. The four quadratic vertex branch separation estimates are recorded separately from the convex fold theorem.

Lean 4.19.0 independently replayed all sources below, exit 0, with no choice or `sorryAx`. The completed results report `propext` and `Quot.sound`.

```
6e150e46195eb94657776cb993eabdd5b5fc5b8d34482e9664fd91d589dbc14e  OrderFreeFoldSeams0315.lean
063bed8cce7c84b5409cdde3086523ed17479cbaaf105fbef03f2615df571b45  OrderFreeIntegralRestriction0315.lean
2c71f6a0493a9dbdacb0f399a7054f5cf372523dfe021f32d7a66228576c2da9  NonlinearDescendingPush0315.lean
755cb3494de63790af6c0b9057c61656e20614337bd6322a1e30bd59358b5218  DecreasingJointCompletion0315.lean
21b547ce044bc99766e8aa8a1999f878108aeb1e70b9876f9668a6764f6bc750  ControlledDecreasingSubstitution0315.lean
f66344414c86d5522be20444cd3b001faf269f6b6f673bf946e9753e72a226fc  UniformDescendingPush0315.lean
529f5f745a77bbb8cb3bbdbe96d93feb2738297c0ab9d7710b1b9172fd07fb6a  QuadraticCriticalSplit0315.lean
416d9a2301298cd7e9a4d3753505d883855f750b392dbeac9bd1f836b984502c  QuadraticDescendingMesh0315.lean
e0dedb7f27fcee08ad431b5f6b01c3cbfe8e87aa923e017d1454a65ba334750b  QuadraticVertexForm0315.lean
cb9e5b79cabaa2dacfdb030a2676112e81474ece03b164871712305bc98004f0  QuadraticBranchRates0315.lean
e2f4c465569ac2edd80fc53e5466683274000e580c6eb5b2ed09f30ab5b85aad  QuadraticAscendingRate0315.lean
c66d2d00fca2098dda410af777b307c50ea0d663b6d47a05fb2994cd47da5e33  QuadraticDescendingIntegral0315.lean
ca0c1f2ceb1eceb89f2a004a0a5bbf8c23a14a35a0f56f21c04ddfa639b4671c  CompletedQuadraticFold0315.lean
```
