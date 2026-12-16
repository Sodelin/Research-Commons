# Exponential on completed heights

`CompletedExpCut0400.exp` constructs a positive Dedekind point for every Dedekind height. Its cuts are witnessed by rational heights on the matching side of the target and their verified rational-height exponentials. No bracket or sequence is selected to define the point. Strict rational log order gives locatedness; rational exponentials supply rounding witnesses.

`CompletedDeductiveExp0400.every` proves that the actual represented reciprocal integral returns the entire starting height, not merely finitely many rational tests. The construction is unique even across independent positive charts; logarithm and exponential undo one another on positive points. `CompletedExpOrder0400` proves strict order preservation and reflection; `CompletedExpRational0400` reconciles all rational heights and the height-one Euler point.

`RepresentedLogContinuity0400` and `CompletedLogDifference0400` prove quantitative log and inverse comparison on a positive chart, with independently completed inputs and exact rational inner/outer widths.

`CompoundingEuler0400.converges` independently proves the actual rational compounds (1+1/n)^n converge to the same e that was constructed from reciprocal area. The supporting modules derive the finite mesh deficit, power log law, and exact height convergence. Equality with the factorial series, the sharper rate for compound distance, and the completed exponential product law are separate obligations.

Principal kernel dependencies: propext and Quot.sound, no Classical.choice or sorryAx.

```
d78335f420c3d41dc18c5753d12eb6cdd243c05ef92074fb83cc3e990dcd493e  SignedLogRepresented0350.lean
1f053dd3510d682b7f5a509da150599f14590714a5e398f24c5ea7672a24aa5a  CompletedHeightLogBracket0400.lean
5dfaa578980b99f24425ffc011b4082f9dbffc4b1c39c9ba188c8f3abdff891b  CompletedLogBracket0400.lean
d54159aafdeaeff2645ec31b1f418caa5efb73d10615c4cea4c05c8df42db7d0  CompletedSignedLogBracket0400.lean
8dea572f762f73a1ca22d0f5b47fc048ba32a723ccdd5f60327224844344dc3b  CompletedExpBridge0400.lean
6da6c85b117abc00bbb594f8745ffcb64792ec56a813066f5798aa1e4771a6f6  CompletedExpCut0400.lean
ea33aef52792c3b49e2b6cfb1403ea93ae1092372ac2ca15536d9b408b6ff3dc  CompletedExpRational0400.lean
ff7345f6a55591047c31116fe40e51c243af96cb5b302fba07b92d39604130d1  CompletedExpOrder0400.lean
9177b6a845bdc29badf12bfe836ffd7a52e5a05d0bf86c9092a403707964c498  CompletedDeductiveExp0400.lean
6a082c55afe34cccc04ffafd5fb8d16a5368165433e35384b186e9f89b972c40  RepresentedLogContinuity0400.lean
439d026a5ba503014d808176362be4464cb22c28baef478586f8191bafb25a97  CompletedLogDifference0400.lean
4e47b8d3b3683a2d70c3b5232e2f71c0b79e4ac9e68f717550dea0a8cd7cbc25  CompoundingRectangle0400.lean
be47bbdbdba85b2a5ba5a2dbf303fc3252a9ce120c2f7386c73626e3cfdf0bc6  CompoundingPowers0400.lean
0a0bdc9810ad3992a84dde140800ee4408ebcd3fc015b4612a203b079934a24f  CompoundingHeight0400.lean
f324ad03c0bfd485dea7a11b5cfd6657cd3e0eb309aec8a453b190df8958f892  CompoundingEuler0400.lean
```
