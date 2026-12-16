# Exact pole extension and canonical center

Lean 4.19.0 (6caaee842e94), 2026-12-16 00:35 UTC. All seven source replays exited 0.

- [CompletedPoleExtension0035.lean](CompletedPoleExtension0035.lean): the regularized local readout takes the stocked leading coefficient at the exact center, and at every sufficiently close completed punctured input admitted by an eventual denominator margin, it agrees **at that input** with the original normalized formula. It is not merely a different expression with the same limit. Both punctured readings are supplied and Cauchy. The pointwise proof is [CompletedPoleIdentity0035.lean](CompletedPoleIdentity0035.lean).
- [CompletedPoleAlgebraic0035.lean](CompletedPoleAlgebraic0035.lean): a target named by a live carrier polynomial plus a proof it is not a root of the denominator automatically supplies the denominator margin.
- [CompletedPoleSeparated0035.lean](CompletedPoleSeparated0035.lean) and [IsolatedPoleGuard0035.lean](IsolatedPoleGuard0035.lean): if the center is known to isolate the original denominator root on the starting window, a rational cut separating any completed target from that center supplies a guarded rational subwindow and the required denominator margin on the original window.
- [NamedBivariateQuotientCongr0035.lean](NamedBivariateQuotientCongr0035.lean): replacing the independent input names by equivalent ones transports one supplied guard, with its reciprocal precision index doubled, and preserves the quotient completion. No second guard over the new representatives and no whole-window guard are required.
- [PuncturedLimitUnique0035.lean](PuncturedLimitUnique0035.lean): cofinal admitted rational inputs suffice to force uniqueness of the exact-center limit; no selected sequence and no use of choice. The generic uniqueness lemma uses only propositional extensionality.

Main declarations use `propext, Quot.sound`, not classical choice. For arbitrary completed inputs a bare negated equality is still not a positive separation certificate. This does not prove a full Laurent expansion, improper integration or the unrestricted FTC.
