# Six lanes: fixed meshes, turn lifts, and minimum suffix panels

## Analysis

1. **Fixed mesh.** For certified rational programs and represented endpoints, choose the number of subintervals from the ambient rational interval and the required mesh bound, rather than from the encoding denominators of the inner endpoint brackets. The finite-report estimate keeps the earlier strict error guarantee and is numerically unchanged under any rational recoding of those same endpoint values. For a positive-width interval the proved minimum under the specified strict mesh-width constraint is its length times the mesh precision, rounded down, plus one. This is a statement about cell counts, not about optimal runtime or the least mesh that would suffice for a particular integrand's actual error. One checked input would have requested 160,854,000,000 cells under the old formula (not executed); fixed ambient and locally minimized variants use 323 and 161 and keep the requested error bound in the example.
2. **Exact quotient residual.** Every safe rational program compiles to signed homogeneous numerator/denominator polynomials and agrees with the actual evaluator. The first-edge coefficient and quadratic remainder are explicit. Finite endpoint paths telescope exactly, including independently re-encoded rational seams. This is not the full reverse FTC and does not assert a uniform analytic derivative limit over varying denominator stocks.

## Turns

3. **Global branch obstruction.** Arbitrarily long identical finite prefixes of observations at east admit actual circle continuations from both sides. A normalized response taking northeast below one quarter and southeast above three quarters cannot give a uniform finite-prefix procedure even for a specified coarse precision. On the represented input family, total existence of just this weakened sector response is equivalent to disjoint-search LLPO; adding the reverse lower-half detection implication gives LPO. The converse constructs coarse sector answers, not full angles.
4. **Positive lift.** For finite walks with adjacent quarter-turn steps or stationary steps, total signed displacement is the endpoint rank difference plus four times the signed seam count. For closed walks the count is independent of the chosen seam; reversal negates it and valid cyclic changes or excursion erasures preserve it. On the completed-circle group, every reachable endpoint admits all integer seam counts. Endpoint alone therefore cannot determine winding. No arbitrary continuous-path winding theorem is claimed.

## Arithmetic

5. **Executable upper bound.** For an n-state canonical divisibility machine, the fixed panel finds one fewer distinct suffix than states by using first accepted words and omitting a maximal-length one. It also attains the minimum possible maximum suffix length. Decimal modulus 16 has eight tests, of maximum length two.
6. **Independent lower bound.** For k fixed suffixes, the identity of a shortest accepted test, or the all-negative case, determines the entire response profile. Thus at most k+1 states are distinguishable. The n−1 cardinality and minimum horizon constraints are both necessary and simultaneously attainable, for both distinct panels of at most the budget and exact slot counts when repetition is allowed. A minimum panel has exactly one all-negative state. Adaptive tests and noisy classifiers are not covered.

## Verification

All 16 frozen files independently replayed in the following order on Lean 4.19.0 commit `6caaee842e94`, with `LEAN_PATH=.`. Of 138 printed axiom probes, 128 were clear; only the ten exact-residual probes in `ReverseResidual1943` use `propext` and `Quot.sound`. No `Classical.choice` or `sorryAx`. [Lean receipt](SIX-LANE-FIXED-MESH-LEAN-RECEIPT.txt).

| Module | SHA-256 |
| --- | --- |
| [FixedCount.lean](FixedCount.lean) | `4d8a6c28f5dec20000bf6cb42732cbe173fdbbafd36797379ba0b25cb6c8fb2c` |
| [AdmittedWindow.lean](AdmittedWindow.lean) | `817d6b690c6f177c397e07219499a0dab1cabaa61f1eb1a70e23ba2b784d313c` |
| [LeastCount.lean](LeastCount.lean) | `829f4b18ec2c545595e6c19bf7c031e55dada521afe925968e666ffcf01fa264` |
| [FixedReports.lean](FixedReports.lean) | `f4eae83a64bf202a941921dbfc6f08b3249f757a7c006e33c5d1b494b2dbbb65` |
| [FixedExample.lean](FixedExample.lean) | `f3e5483154191c5689258617d3ea172f748abdac9c3fe125a883d490e802fa64` |
| [FixedRecode.lean](FixedRecode.lean) | `e4f740088cfe78afb5f93c459567555364b85d5c4c9b6e1114246ea789566bd5` |
| [TurnNames.lean](TurnNames.lean) | `8d3afca2d0e2a69ef0b51569ef1bdf6e7b7675e0733c4ea9a29f686649a7a53a` |
| [TurnBranch.lean](TurnBranch.lean) | `eabe654ce535f20b683fdc31d645a59292b3e39594d6204e2dd64f3616d2f735` |
| [TurnCost.lean](TurnCost.lean) | `ba01b1650a97f0cfed0daeeb9eaeadfc9e904dc3e9cfd013c72591a880aede89` |
| [PanelSpec.lean](PanelSpec.lean) | `d018188606563fcd45fbbd8467cc096c164d1502908703bf6ffa15043524c3ac` |
| [SuffixPanel.lean](SuffixPanel.lean) | `001e1fd6f06b4dea95b75bc111258d3372288ee47199c8b495a418683042e902` |
| [SuffixPanelBound.lean](SuffixPanelBound.lean) | `183ae6e6b8858caa7fe5c361ee960a31f780aed68dd82dcfd88f9474d3c767fb` |
| [SuffixPanelExact.lean](SuffixPanelExact.lean) | `d812b21d9d6aa47557c496a80438106e24f4cf5bf874a7e464bcbfbb1302210f` |
| [SuffixPanelTight.lean](SuffixPanelTight.lean) | `e788a09f77bb1f61b5c6fae828ba4d45e7d8144a117dcca3d5d2ce135323ffdc` |
| [TurnLift.lean](TurnLift.lean) | `5c40afe1d9383034e2e2b57f8a545e52a7489c23e7506be25af24048e94fe22f` |
| [ReverseResidual1943.lean](ReverseResidual1943.lean) | `4c758bf9f5feb3add0bb9ae433c6107669e159320a5005a43edbf095e01e1981` |
