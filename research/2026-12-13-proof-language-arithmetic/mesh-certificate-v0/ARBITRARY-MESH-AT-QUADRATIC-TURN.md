# Arbitrary mixed meshes across a quadratic turn

`QuadraticCrossingMesh0320.convexAmbient` proves that every sufficiently fine mixed source mesh crossing the rational turning point of a convex quadratic gives the same completed value as the two-branch construction. Only one guarded target chart is supplied. In the source, the expansion center is the stationary point; the endpoints are independently represented and strictly straddle it. `returnsZero` proves exact signed cancellation when the two image endpoint names agree.

- `MixedSeamClamp0320` first splits arbitrary rational meshes at the seam and then clamps only tags lying on the wrong side. It keeps the cut grid, including zero-width cells, and charges a width-weighted error. `ControlledMeshSeam0320` derives one cutoff handling every late mesh.
- `CompletedMeshSeam0320` keeps the expansion-center chart independent of a branch's endpoint interval. `IndependentCentrePin0320` then retags the two branches at the exact stationary center, without requiring independently chosen numerical center representatives to lie in both branches.
- `SubchartGuard0320` derives both narrower target guards from a single broad chart. The denominator margin, coefficient bounds and contraction constants are inherited, not supplied again. `GuardedQuadraticQuotient0320` derives a uniform control on the Jacobian-weighted pullback, including at zero Jacobian.
- The source is the actual joint mixed-mesh family, not just pre-split sums. The result is local to guarded regularized quotients and a convex quadratic; it is not arbitrary nonmonotone substitution.

Lean 4.19.0 independently replayed all sources below, exit 0. The culminating theorems report only `propext` and `Quot.sound`, without choice or `sorryAx`.

```
984cd759b9e8a3e97e894922b951a5650e53c6352046e51bc70ca38c5f158fb4  SubchartGuard0320.lean
ef9d0cd9f7850ea82d354cf5cdbe9f5303ff5e7cbcd8d7d7f5b5305593277968  QuadraticSingleChartFold0320.lean
3438b4d2dbb4db06bfd0543579640b940bfbf4554239c1801b06765bec84d6e9  CompletedMeshSeam0320.lean
6ef2ff240e54a080ee655d5b3a624de010abce10732f83fbedec8507153763a3  BranchSubstitution0320.lean
40b5a0cd7bea0ee0d55a20b875debf7b3220668812b073ba3af578685a47fc2e  CompletedBranchGlue0320.lean
9de447ca67932ee328d434ffb2abd6ae28aedff7b29f12b7c928189cdc190f0b  MixedSeamClamp0320.lean
fe90605d0897ffd36a2e2c5b5a4a5207210aaa6c5d92b0dbc246a42e5454104a  ControlledMeshSeam0320.lean
0511a82789af08265b22a91856f533c77d7b87a5d1cb0968e257606dabf2dd8e  GuardedQuadraticQuotient0320.lean
7bf198e9a8f0deef0f68ee1cccaf47a1e10441ad0244a0b67199f16e984dccc9  QuadraticFoldImage0320.lean
92ce51a1f3250b602bbd656417bfd3c15df1531475a5c9e6442dec7a7c552d89  IndependentCentrePin0320.lean
b72d0a26eaa0f5c253408b16ef4ba490a8f0cfde518ff3415d0ff11f04db686c  QuadraticCrossingMesh0320.lean
```
