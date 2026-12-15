# Point edits, a dense countable obstruction, and finite budget discovery

Deductive foundations project, Sodelin. Builds on `b4566493facf9d767ce061fe4e59b79f65b6362e`.

- **Arbitrary integrable graph.** `OrdinaryPointEdit.interior` starts with any supplied, ordinary-integrable graph on a rational window. No original seam or choice of derivative is assumed. Replacing the fiber at a strictly interior rational point preserves integrability exactly when the replacement set is bounded; in that case both strict tests are unchanged. `roster` composes any finite list of such edits, even with repeated positions. It is a sufficient result, not an iff for a roster whose earlier unbounded edits can be overwritten.
- **Endpoints included.** `EndpointPuncture` proves both endpoint replacements by padding with a positive-width zero piece whose seam ordinate is deleted. `ClosedPointEdit.criterion` and `preserved` then give the same sharp result for every included rational point of the closed interval, even aliases of an endpoint.
- **Countably many bounded edits are not enough.** `OrdinaryDenseEdits` gives a countably addressed set covering every rational tag. Starting with the zero graph, allowing value one as well at all these points gives exact zero-sum and one-sum meshes at every cutoff on the unit window. Ordinary tagged integrability fails. This is about rational tags and a dense exceptional set, not an assertion about all infinite exceptional sets.
- **First winning budget.** `SpikeLadderFirstBudget` establishes the adjacent crossing criterion, and an executable finder using only exact Boolean comparator receipts up through a known winning endpoint. The monotone winning tail gives an abstract finite horizon. It does not supply a comparison oracle or turn a non-winning predecessor into a certified strict loss instead of a possible tie.

## Independent Lean 4.19.0 replay
Exit 0. Twenty-six axiom-free probes; one unused-variable linter warning.

```text
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
e5344607e4d06b5319f504b446cf2f45207987b6223c57d86824e13e3476c794  OrdinaryPointEdit.lean
'OrdinaryPointEdit.roster' does not depend on any axioms
'OrdinaryPointEdit.pointwise' does not depend on any axioms
'OrdinaryPointEdit.congr' does not depend on any axioms
'OrdinaryPointEdit.edit_split' does not depend on any axioms
'OrdinaryPointEdit.interior' does not depend on any axioms
2141cfec4f8b2044c070f3c257efaa4a3c04922581e8d237d0cab558c7719fec  OrdinaryDenseEdits.lean
'OrdinaryDenseEdits.rational_listed' does not depend on any axioms
'OrdinaryDenseEdits.flat_cut' does not depend on any axioms
'OrdinaryDenseEdits.dense_edits_destroy_cut' does not depend on any axioms
1327a566b485a08585fa17fe151c80f46b2223374f4c63b2ed54ebcddc088543  EndpointPuncture.lean
'EndpointPuncture.zero_regular' does not depend on any axioms
'EndpointPuncture.zero_late' does not depend on any axioms
'EndpointPuncture.padding_left' does not depend on any axioms
'EndpointPuncture.padding_right' does not depend on any axioms
'EndpointPuncture.left_shape' does not depend on any axioms
'EndpointPuncture.right_shape' does not depend on any axioms
'EndpointPuncture.left_replacement' does not depend on any axioms
'EndpointPuncture.right_replacement' does not depend on any axioms
'EndpointPuncture.left_iff' does not depend on any axioms
'EndpointPuncture.right_iff' does not depend on any axioms
1275613e151deb81d87d2796a582e36a839b40dab578bf1ec9f9af58709532db  ClosedPointEdit.lean
'ClosedPointEdit.preserved' does not depend on any axioms
'ClosedPointEdit.criterion' does not depend on any axioms
24ff2e39fea99f6428d4533121b7e321ac53d5f80fc20fb1023ef7c51fd2f232  SpikeLadderFirstBudget.lean
SpikeLadderFirstBudget.lean:59:20: warning: unused variable `j`
note: this linter can be disabled with `set_option linter.unusedVariables false`
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.strict_exact' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.winning_tail' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.first_succ' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.after_tie' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.first_diagnosis' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.fromFinite' does not depend on any axioms
```
