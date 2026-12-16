# The reciprocal integral at the constructed e is exactly one

**Result.** `EulerRepresentedValue0345.taggedLogE` proves the ordinary represented tagged integral of the literal reciprocal graph from 1 to the previously constructed Dedekind point e agrees with the exact constant 1. `logE` gives the orientation-free intrinsic readout. `uniqueSolution` is uniqueness on the common positive chart [1,8]; the prior inverse-cut package already proved uniqueness from every rational comparison with x>1.

**Mechanism.** An exact rational bracket of any requested precision puts the integral readings at its left and right endpoints strictly on either side of one. Reciprocal rectangle bounds control the actual represented increment from the completed point to either rational endpoint. An alleged strict error at e eventually exceeds the entire increment available in the bracket, contradicting the endpoint reading. Endpoint sampling stays independent, and no comparison against exact equality is required when choosing the bracket. `RepresentedLogEndpoint0345` removes the redundant extra outer witness when one endpoint is literally rational.

**Independent check.** `LogPrefixAtEuler0345.logarithmOne` obtains the same exact constant using the family of rational-coordinate readings of e and their ordinary mesh prefix integrals. It proves supply, Cauchy and agreement without selecting a sequence or synchronizing independent meshes.

**Reusable forms.** `LogBracketValue0345.agrees` accepts an arbitrary rational anchor and height in a common positive chart: certified arbitrarily narrow rational brackets with opposite height tests force the represented integral at the completed point to equal that height. Its uniqueness theorem does not assume an ordering of candidate points. It is a certificate consumer, not yet an existence theorem at every height. `EulerScaleInvariance0345.scale` transports the exactly-one integral to any positive rational rescaling of the endpoints.

Main kernel dependencies: propext and Quot.sound; neither Classical.choice nor sorryAx.

```
b17f8adb4696f8cdd4c10ca0ec9453234b8d8d21f9bb52fbf87b10c70db602fd  EulerNarrowBracket0345.lean
db6b8c86fdae3ea1b4249694913f0ff7d89f64e0f88c9c4a473fd821cc68f191  EulerBracketReadings0345.lean
7d9e4507b55db360aaf3e3bd662a351920c718a2274e36bb3b960b68a83226ec  LogRepresentedRational0345.lean
8235dd1e53b5566195d99c321fffc836c4221a506389ebcb66e071588bef5957  LogSeamCuts0345.lean
a6cbe249340314e058ab221f90e7e08ce12d309d1eaaa4cca80e5a4727ecba8d  RepresentedLogEndpoint0345.lean
6d44a53b6bbe50be8940d9116839c80c2aa7156f091c23816679abecd78a8603  EulerRepresentedValue0345.lean
07b24ba981006f2bfdd642c67f4e1427f32d5531221e9faade1de79bfbf49681  EulerScaleInvariance0345.lean
df480ade65ee9acd78651262149ca2e52b0693ab6249fde3f7154009b79970ce  LogBracketValue0345.lean
b88ff76e2b9959d99dae3d5e7d90b9b5c3aa2c74e595b53ab3d235b4b49983c9  LogPrefixAtEuler0345.lean
```
