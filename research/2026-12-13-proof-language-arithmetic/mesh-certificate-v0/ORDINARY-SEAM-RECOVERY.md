# Ordinary integration across seams without a matching derivative

Deductive foundations project, Sodelin. Continues `0b7a3aa5f5ccecc2023ed0817a237abf22a60dc7`.

- `OrdinaryFreeSeam.finite`: For any finite plan of strictly positive adjacent windows with arbitrary relational graphs, the globally unaligned ordinary tagged integral exists exactly when each local ordinary tagged integral exists. No shared derivative, shared ordinate at a seam, or additional seam bound is assumed at this interface.
- `OrdinaryFreeSeam.finite_exact`: For all strict tests, the exact cut for the unaligned ordinary integral agrees with the aligned pairwise readout of the underlying uncorrected pieces. `exact` exposes the binary cut-sum law.
- `CanonicalKinkBare.no_modulus`: the kink still cannot be admitted as a jointly uniformly continuous secant packet, regardless of the chosen diagonal. This version removes propositional extensionality from that obstruction.
- `KinkReverseFTC.ordinary_exact`: for two local packets on positive adjacent intervals, agreement of the **primitive** at the seam suffices to recover the actual whole ordinary integral as its endpoint increment. The slope graphs may differ. Its concrete kink integrates to one on the interval from minus one to one, although the slope ordinates at zero are different. This does not produce a derivative at the corner or prove an arbitrary point-change result.

The proof only concerns finite plans and rational windows here. It does not assert ordinary recovery for infinite seams or arbitrary endpoint discontinuities. Finite structural induction in the plan theorem is explicit.

## Reproduction
Lean 4.19.0, independently replayed with the checked predecessor modules. The receipt follows.

```text
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
daec84fbe9c7af108a38f378cf0855eae05aad462bce6ef62d19fcec36afdafa  OrdinaryFreeSeam.lean
'OrdinaryFreeSeam.finite_exact' does not depend on any axioms
'OrdinaryFreeSeam.finite' does not depend on any axioms
'OrdinaryFreeSeam.criterion' does not depend on any axioms
'OrdinaryFreeSeam.exact' does not depend on any axioms
642aa37104d3ad44c4d473fea07978d69c799613f29e72d3493e5efa5ae5c03f  CanonicalKinkBare.lean
'_private.CanonicalKinkBare.0.CanonicalKinkBare.points' does not depend on any axioms
'CanonicalKinkBare.seam_value' does not depend on any axioms
'CanonicalKinkBare.left_exact' does not depend on any axioms
'CanonicalKinkBare.right_exact' does not depend on any axioms
'CanonicalKinkBare.no_modulus' does not depend on any axioms
70b9bf61d4a5ee2f2a1e8d92d53785c8363c5a97701f37b55e8a0405295c8337  KinkReverseFTC.lean
'KinkReverseFTC.increment_splice' does not depend on any axioms
'KinkReverseFTC.base_exact' does not depend on any axioms
'KinkReverseFTC.ordinary_exact' does not depend on any axioms
'KinkReverseFTC.fixture' does not depend on any axioms
'KinkReverseFTC.two_ordinates' does not depend on any axioms
'KinkReverseFTC.graph_formula' does not depend on any axioms
```
