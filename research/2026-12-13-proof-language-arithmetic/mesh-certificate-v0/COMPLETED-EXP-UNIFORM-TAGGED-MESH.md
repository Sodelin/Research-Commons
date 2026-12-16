# Completed exponential: uniform tagged-mesh error

Lean 4.19.0 kernel replay; three independent lanes reconciled. Scope: arbitrary finite ordered binary trees subdividing an admitted bounded completed interval, with actual independently represented endpoint and ordinate names. The graph is on completed points directly. No assumption that a rational tag has a rational ordinate. No chosen rational sampling history.

- `RealTagTree0420`: completed graph, ready scores, old rational-closure embedding, exact primitive telescope. `RealConstantQuadrature0420.allTrees`: arbitrary completed constants give exactly width times ordinate, for every admitted tree. No axioms for these declarations.
- `RealTagAudit0420`: fixed rational cell, independent agreeing ordinate names and saturated rational score representatives. `WeightedReal0420`: a named secant closeness bound gives exact width-scaled error on coordinated rational witnesses; shared seam readings telescope the error to total width, not number of leaves. The tree telescope is [propext].
- `ExpUniform0420`, `ExpSecantBand0420`, and `ExpSecantUniform0420`: bounded chart, exact secant cut band, and a uniform modulus for the actual derivative on bounded completed height intervals, both orientations. `CompletedPointApart0415`: metric apartness suffices in the pointwise derivative, without a prescribed direction.
- `RealFineClose0420.ends`: a fine outer rational bracket implies metric closeness of the actual completed tag and both endpoints. `RealMeshReverse0420`: exact increment and controlled tagged scores can be carried together through arbitrary refinements.
- `RealExpMesh0420.uniformMesh`: for all positive precision e there is one fineness threshold before any completed endpoint names, tags or tree shapes. For every admitted tree, its actual score and a ready name agreeing with the actual exp increment have cofinal rational witnesses with error bounded by actual read width/e. The proof derives interior bounds from the outer endpoints, inherits windows through seams, and uses strict cell order only in the secant comparison. [propext, Quot.sound], no Choice or sorry.

Remaining: directly prove supply of arbitrarily fine meshes for arbitrary completed endpoints and package the cofinal estimate as an ordinary integrability/equality theorem for exp. Neither that result nor a generally applicable FTC for all completed graphs, ODE uniqueness, or a PDE result is claimed here.

Replay SHA-256:
```
998f2ceb9b54c5c84609a2935efec5e3788d3a265a1d499c4d921c229b820257  CompletedPointApart0415.lean
1a71918d1632ad81770c719c7c1f8005b36d9410236bd30457742b048dcfd573  RealTagTree0420.lean
1e532dc959dc1a2be625434867862024f47df3e16658cea65d441064bcf583d1  RealConstantQuadrature0420.lean
2748db63a5164464fc76bfeb877354bc0fe532240e75f291ea6673fff0857473  RealTagAudit0420.lean
58093eef215f664c1e257465d00a936cc182d71da15f3d52cca96450d4394eb8  WeightedReal0420.lean
59a82f33b2d8bf4c981890d6a21cccb570f1c5cdf49c8a674393b799072f0aa8  ExpUniform0420.lean
dde25f5a91465b1641fafcc938ed2c796c2c696e03a1279b429d22ee0f46fa86  ExpSecantBand0420.lean
540d6998a626ad12ec5eaf6f381979513b7dc885be9acbaf8b4bdd7e1c7d82c3  ExpSecantUniform0420.lean
081e13657d5e5eb36bb36e13de50a813c84ce5f09fee08e2f43b7c73cc3c5889  RealFineClose0420.lean
16f6c5b2981dfd13790738dd66e75d876ab03f6c07d7c2e48286fb1163d348a3  RealMeshReverse0420.lean
3f08fb5bea91872ae805a539df591a9b9996b58ceab2bfd26c5405d9b0bba2d5  RealExpMesh0420.lean
```
