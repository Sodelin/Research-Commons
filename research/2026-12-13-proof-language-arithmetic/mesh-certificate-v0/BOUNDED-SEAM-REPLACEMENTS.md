# Replace ordinary readouts on a finite subdivision

Deductive foundations project, Sodelin. Builds on `a3283179cc85d62e693e7a9fbf80c5e5afee54c2`.

**The general rule.** `OrdinaryCutReplacement.transfer` requires a supplied replacement and equality of all strict lower and upper tests; the replacement's cut laws are derived, not assumed. `paired` and `finite` compose these replacements on an arbitrary common subdivision of strictly positive rational windows. It is equality of the readouts that matters: the graphs need not agree pointwise. This is a transfer theorem, not a claim that arbitrary graph changes preserve an integral.

**The exact single-seam boundary.** With integrable sides and a strictly interior rational seam, `PuncturedSeam.iff_bounded` shows replacing all old seam ordinates by any specified set preserves existence precisely when that set is bounded. It may be empty, multi-valued, or incompatible with either side. `replacement` preserves both strict cuts, with rational aliases treated as the same site. `OrdinaryUnboundedPoint` gives an independent obstruction, including the explicit graph that is zero elsewhere and has every ordinate at one included point. `FinitePuncturedPlan.exact` composes independently bounded replacements across any finite positive subdivision; this last theorem claims sufficiency, not a new converse for the general tree.

**Independent arithmetic.** `PeakLadder.readings_cofinal` in `SpikeLadderCofinal.lean` proves that each qualifying ladder eventually has a reading below any positive represented bound. The hypothesis is the existing realized bounded absolute-integral budget, not a separately assumed decay rate. The proof uses a finite lower bound on cumulative stock under the contrary premise. `SpikeLadderHorizon` checks eventual strict keep and forces the optimal pattern in that regime for all represented crops. If a tie occurs, all earlier budgets strictly favor skip and all later ones strictly favor keep. This does not compute a least winning index without additional comparison information.

## Replay
Lean 4.19.0, exit 0. Twenty-four axiom-free declaration probes; one unused-variable linter warning.

```text
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
a5343de766e6d49b362ca5caa034810a5f6d9ebb33c5348cb1da1192b0df2334  OrdinaryCutReplacement.lean
'OrdinaryCutReplacement.transfer' does not depend on any axioms
'OrdinaryCutReplacement.paired' does not depend on any axioms
'OrdinaryCutReplacement.finite' does not depend on any axioms
3a38a4f61d4ea0c279422fead0b1237c3112bcbe867022ae901b886b84c486d2  OrdinaryUnboundedPoint.lean
'OrdinaryUnboundedPoint.fiber_bounded' does not depend on any axioms
'OrdinaryUnboundedPoint.unbounded_fiber' does not depend on any axioms
'OrdinaryUnboundedPoint.no_cut' does not depend on any axioms
'OrdinaryUnboundedPoint.outside' does not depend on any axioms
'OrdinaryUnboundedPoint.dense' does not depend on any axioms
'OrdinaryUnboundedPoint.amended_no_cut' does not depend on any axioms
269352561d93278ae51fd74c72bd737b80d36d288f49c167b2f51a37811d8ed6  PuncturedSeam.lean
'PuncturedSeam.denseL' does not depend on any axioms
'PuncturedSeam.denseR' does not depend on any axioms
'_private.PuncturedSeam.0.PuncturedSeam.splitGraph' does not depend on any axioms
'PuncturedSeam.ready_sub' does not depend on any axioms
'PuncturedSeam.replacement' does not depend on any axioms
'PuncturedSeam.iff_bounded' does not depend on any axioms
c068e7c3ab760d2766202384564175c985dc06f4be55c1937a71a70125c04acd  FinitePuncturedPlan.lean
'FinitePuncturedPlan.exact' does not depend on any axioms
7a70b3997ea3488c3971a63447d0540287fd0cabd180466cecd3ac4dad4b4f24  SpikeLadderCofinal.lean
SpikeLadderCofinal.lean:33:57: warning: unused variable `hq`
note: this linter can be disabled with `set_option linter.unusedVariables false`
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.accumulation_bound' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.readings_cofinal' does not depend on any axioms
02f5be4be78599d4d0fb11ac58c66651e64a707b184141683ba3c7a5d1ddc4e8  SpikeLadderHorizon.lean
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.crop_positive' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.strict_keep' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.strict_skip' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.eventually_keep' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.eventually_unique' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.tie_boundary' does not depend on any axioms
```
