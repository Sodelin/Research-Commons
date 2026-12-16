# Ordinary exponential integral and structural algebra

Verified with Lean 4.19.0. Three coordinated lanes (completed mesh supply, uniform convergence, rank-two tensor) and root integration.

## Actual exponential integral and IVP

- `CompletedMeshSupply0425.openSupply`: arbitrary positive fineness and strictly ordered completed endpoints admit a tagged tree. Only asks for a completed ordinate at every rational tag strictly between the endpoints. Rational seams and collars are constructed from the two completed cuts. This does not require a sampler, a rational ordinate, or a supplied chart.
- `RealExpConvergence0425.uniform`: one threshold for every completed mesh across a bounded closed height interval; its entire completed score name is close to the actual exp increment.
- `CompletedMeshIntegral0425`: actual aggregate mesh readouts are supplied and Cauchy, give a completed point, and its name agrees with the actual increment. Each admitted output satisfies both mesh fineness and independent arithmetic precision; the mesh supply theorem rules out vacuity. `ExpFTCPoint0425.actual` identifies the actual completed integral cut with exp(Y)−exp(X) at every strictly ordered pair of completed endpoints without asking for a chart. This is the single actual integrand exp, not the general FTC. Audited [propext, Quot.sound], no Choice/sorry.
- `ExponentialIVP0425.existsSolution`: explicit completed exp solves y′=y, y(0)=1 globally; same independent two-endpoint/apartness derivative. No general ODE existence, uniqueness, or PDE is claimed. [propext, Quot.sound].

## Integer-free structure and explicit laws

- `SignedBasis0425`: finite named signs and basis symbols only. Signed quaternion units satisfy the identity, inverse and associative multiplication laws. Doubling their basis shows the two placements of parentheses can produce opposite signed outputs. No scalars, integer coefficients, or extra logical axioms. Signed basis units only, not the full linear algebra.
- `SignedBasisTwist0425.recoversTable`: the whole quaternion basis table follows from parity of two repeat rules and the single anticommuting swap. `independentSwap` with the companion associative commuting model shows that the swap is not forced by the square rules. No logical axioms beyond the kernel rules.
- `Tensor2Universal0425`: explicit rank-two free tensor product over integer coefficients, unique pointwise linear factorization of every stated bilinear map, and determinant contraction via the difference of the two distinct cross slots. `Tensor2Scalar0425` removes integers from the core property: it uses only the explicit `Ops` scalar laws and target action laws, no quotient, real field, order, or chosen extra basis. Not a theorem for arbitrary modules or ranks.
- `AbstractDoubling0425`: formulas for general coefficient tuples with abstract operations and sign; checked basis identities and the concrete octonion computation without rebuilding integer coefficients. The nonassociativity witness requires that the scalar unit differ from its negative. No full algebra law, normed division theorem, or recovery of a coefficient system from an empty language is claimed.

Replay SHA-256:
```
1ef93c81b3859465634548374cc1e1a95292b7f9c3056b2888ac40c5de73ef2f  RealExpConvergence0425.lean
2821f09dba9cc10aafa35b6f7dd0f66354119f354bd5933deb7510797f2140d5  CompletedMeshSupply0425.lean
558f10f56033437e0c4cdc352f90db0996a4911dfb5dff4315ee859137fa04f6  CompletedMeshIntegral0425.lean
58fcf8558b27a5a955f1aa54235e624b29fef89eaced8b353542b59a4cc92bb7  ExpFTCPoint0425.lean
984b978cf2e8db25b6cb8fdb2a0cd2ad524efec81d809c16cd77f18a0a582674  ExponentialIVP0425.lean
15ef24901c420c6912df09b2630328563ad704a5011ca9b5338007d5eb372daf  SignedBasis0425.lean
170309218ae5c3269394837805f85d8bec2f10efd38a6fe842ee641c5600e876  SignedBasisTwist0425.lean
f499e963fd824591d5b1c374fb48114e2356229c002a12651381eb80b74efe0a  Tensor2Universal0425.lean
9d345bb9916ed8f4e951f2d29e0c17f0f452d4c838d966e2e5f25650a351e1be  Tensor2Scalar0425.lean
5417f2678ef5e8b1f302626a8f7247d15bd960cba055dcfc7d60333b95d829de  AbstractDoubling0425.lean
```
