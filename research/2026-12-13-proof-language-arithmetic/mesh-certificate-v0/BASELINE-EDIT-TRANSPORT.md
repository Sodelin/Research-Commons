# Signed edits relative to a reference graph

Deductive foundations project, Sodelin.

`ConservativeTags.sufficient` transports the ordinary tagged cut of an arbitrary integrable reference graph to its same-tag translation by zero-optional edits, when the edit graph has Cauchy ordinary sums. It preserves both strict cut tests. The reference graph need not be single-valued or defined at every tag.

`SignedBaselineLift.necessary` is the reverse implication under an explicit coverage premise: every late edit reading must be represented by the difference of a late changed reading and a late reference reading. If both of those graphs integrate, the edit graph then integrates. A lift is not inferred merely from two separately sampled sums. This reverse interface composes with the previously checked signed-height criterion. It does not establish an unconditional reverse implication without coverage.

`checkBracket` and `finishBracket` separately verify exact finite-budget bracketing: valid loss-or-tie and win receipts at consecutive exponential capacities certify both exterior ranges. Inside, exact queried comparisons yield the first strict win, without replaying exponential search.

Independent Lean 4.19.0 replay, compiler exit 0 for all three modules. All eight named axiom probes reported no dependencies. Mathematical hypotheses and structural recursion are retained.
