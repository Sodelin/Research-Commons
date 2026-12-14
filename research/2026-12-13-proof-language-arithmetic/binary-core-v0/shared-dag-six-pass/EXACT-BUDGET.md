# Exact budget certificate: 7 and its successor

Rules: leaves 0 and 1 are free; a new row adds two already available values; using a row again is free. The charged size is number of rows, not pointer bits, primitive action executions or wall time.

`single_exact_search` proves that the finite snapshot enumerator covers every legal program within a supplied budget and includes only legal snapshots. `seven_no_three` uses kernel reduction to exclude 7 with three or fewer rows; `seven_with_four` checks the explicit 2, 3, 6, 7 trace. The consecutive-target deletion theorem removes at least the row producing 8 from any joint certificate while preserving a valid certificate for 7. Therefore `pair_seven_eight_exact` checks both directions: five rows suffice, four do not. This is a genuinely checked optimum under the stated rules, not a best observed run. The distinct 135-row large benchmark is still only an upper bound.

Search completeness assumes finite legal extensions per snapshot; this does not require knowing or guessing a candidate optimum in advance when a finite upper certificate is already available. The proof uses finite recursion on the allowed budget. The cost rule and semantics of a legal primitive row are explicit inputs, not derived by this optimum. For arbitrary action semantics, contextual observations and continued validity of the summary are also separate.

Lean 4.19.0, exit 0, SHA-256 e1adda20cb1ae499df7296dd1cc1c440832920b3d9ce394cb3e6baaefb72de27. New results report only propext and Quot.sound; no Choice, sorry or native-decide trust.
