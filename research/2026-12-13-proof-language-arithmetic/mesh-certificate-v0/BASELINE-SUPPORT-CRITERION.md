# The signed-edit test on incomplete baseline support

Deductive foundations project, Sodelin.

The baseline is an arbitrary integrable rational-tag graph on a positive interval. An edit is optional: zero is always allowed. A nonzero edit can enter a tagged sum only where the baseline actually admits a reading.

`VisibleConservative.signed_criterion` gives necessary and sufficient conditions for ordinary integrability after edits: the visible edits are bounded on both sides, and the aggregate widths of fine cells tagged in either signed superlevel vanish at every positive rational height. Unsupported edits are not counted. The original exact lower and upper cut tests are preserved. No requirement to have a baseline sample at every tag. The reverse proof keeps every nonzero edit at its actual common tag and can retag zero-only cells inside their original positive-width cells using density.

`OrdinaryNeutralLift` independently gives the reverse coverage for arbitrary pairs of graphs with dense exact common readings. `OrdinaryJointDefect` establishes the sum of actual same-tag differences for any two graphs. `CommonReadingEdits` gives equivalence and preservation directly for any alternative graph sharing a reading everywhere with the integrable reference. `BaselineObservability` identifies exactly what can be recovered before taking a limit in the special case of a single baseline value up to rational aliases.

The independent arithmetic adapter accepts exact receipts at any two separate budgets. Comparisons are needed only inside the bracket; adjacent receipts themselves certify the first strict win. The low endpoint can still tie or lose. No arbitrary real comparator construction is claimed.

All seven source modules independently replayed in Lean 4.19.0 with exit 0; all 22 named axiom probes reported no dependencies. Proof hypotheses remain explicit.
