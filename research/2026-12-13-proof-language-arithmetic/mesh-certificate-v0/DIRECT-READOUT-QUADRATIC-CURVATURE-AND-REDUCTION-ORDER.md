# Direct structural readouts, quadratic curvature, and reduction order

Lean 4.19.0 (6caaee842e94), ordered independent replay. Separate semantic determination from executable decoding and from identifiability in unrestricted models.

- **Order of removal:** RemovalOrder0511 transports consequences under fixed rules exactly when retained seeds regenerate the original seeds. The hub example has an unbounded gap between a locally irredundant basis and a smallest basis. These are isolation theorems, not a global project optimization or an assumption audit of all Lean.
- **Readouts, not hidden reconstruction:** PairwiseGauge0510, StarGaugeReadout0515 and SparseGaugeLedger0515 give exact triangle/direct star recovery and the sparse boundary (coverage and loop consistency; a nonidentity return rules out a consistent normalized placement). DirectReadout0516 and DirectFibreReadout0516 distinguish uniqueness on inhabited fibers from available representatives or executable evaluations. A collision is a constructive impossibility certificate. TurnReadout0512 can use local invariance on represented quotients; no claim that arbitrary raw readings have a representative.
- **Turn and tensor:** TurnTensor0511 identifies an axis by a square tensor rather than an arrow. TurnAlias0512 distinguishes discrete sampled residue from frequency and proves additivity for tensor product actions under their given covariance. TensorDiagonal0511 and TensorOrderedWitness0511 show that symmetric tensors are recovered from diagonal probes under additive cancellation and doubling injectivity, while ordering information can be invisible even to every diagonal probe. Smooth angular differentiation and normalization are not claimed here.
- **Finite curvature:** QuadraticLine0512 recovers the symmetric bilinear lift from genuine quadratic line restrictions sampled at 0, 1 and 2 in every direction, under stated scalar laws, without division. The relation uniquely identifies an existing coefficient; it need not produce a coefficient from arbitrary data. All eight checked declarations in that module have no extra axioms. QuadraticStencil0515 gives a direct rational value readout at every rational argument, exact increment, and finite local certificate; two probes can fix a secant but not the endpoint slope. This is a quadratic theorem, not a general continuous Hessian identification theorem.
- **Analysis transports:** ExemplarRegularity0512 transfers a stronger derivative modulus from an already identified exact trajectory. ScalarShiftExemplar0512 reduces the anchored scalar ODE flow to one displacement while retaining the explicit Bar for pointwise uniqueness. ScalarJetTensor0516 realizes all finite iterates as actual derivatives under its ordinary anchored uniform input; ScalarJetSeparation0516 separates the algebraic outer-product identity from the calculus needed to identify the columns. All cross-row/cross-order minors vanish already for the separated algebraic model, with no differential, nonzero or division premise in that algebraic identity.
- **Separate hand benchmark:** for a two-variable quadratic over a field with at least three elements, five arbitrary exact point readings can identify at most two independent curvature combinations; six suitably placed readings identify all three. Proof quotients out affine evaluation; collinear readings expose at most one curvature combination. Deterministic adaptivity cannot improve the per-transcript bound: the exact same transcript is obtained by adding any polynomial vanishing at the points actually queried. Over the two-element field one recovers only the mixed coefficient even from all points, since squared inputs equal inputs. This general sampling-rank result is hand-checked, not a Lean theorem in this package.

```
a7ad60c823d3afde024310b55f09d7b84a2a1425abc265a45f71955f2f76c8dd  RemovalOrder0511.lean
7f52b896ac608d2d47decfb183c783de28abbea71db3cb25b0c22d42ec2d8b59  PairwiseGauge0510.lean
c6b97d471d5ae83a24f915a99acc44884dbacf42505e55b7a07d515d1e818a4c  TensorDiagonal0511.lean
3af1559c6408701a164cbdbee9fbea59fe319a144fb36cfd7ca663f4954af6f0  TensorOrderedWitness0511.lean
b197e1860dd5542901d271d93f096ab9918f93d86d84f9c7f97e927088495852  TurnTensor0511.lean
f7c3bf8eebbed4f3fc4f121ee5ec6e46ae53df2b9af167e7614d5ae2c9405694  ExemplarRegularity0512.lean
95f111181ae23c8aec7de8da5684c1df416910dd498767699435696680345b63  ScalarShiftExemplar0512.lean
db986c83bc9e296f6223ae69b87d3a4eeb85b5dae4bf74b1b88d2cddb683efa7  TurnAlias0512.lean
3b3c85737d90a478192e00d5251efdb052d751d98089a833fc2a1386f031abd8  TurnReadout0512.lean
fbc645e94dc8fd8bd2f169d6f2a777ded5077af2523ff8dbbce9ac9639961e0e  QuadraticLine0512.lean
0fdd7a2aab4a305591affe226c39272081ecef097e56241dbed47c66c60397db  StarGaugeReadout0515.lean
988098d75913710956c70bb4d9e3e3070d0821af4218590aaadcd97690744028  SparseGaugeLedger0515.lean
3252f5b58ec779d73213ef26d36cf4dd4db163644059449d878321574d4cebcc  QuadraticStencil0515.lean
e3383d6657e6efe81cd3bca10abb994a4fe8fe6d1216c66b2eda2e4ae0bf69af  ScalarJetTensor0516.lean
8d6e200ee779aae4e04b3a08fdf29b41418385b074f5b1b18e4930621e42a2ba  ScalarJetSeparation0516.lean
f2fe247c2c1c1c7de5465cec34a24e77c599a1c87fb49eb73f8a0675a54d1921  DirectFibreReadout0516.lean
a16dca4c163b57fb2580351202474f33185b165bba4903414e6e28d05f671fd6  DirectReadout0516.lean
```
