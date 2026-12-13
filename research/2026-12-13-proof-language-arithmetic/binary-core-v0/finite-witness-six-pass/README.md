# Six proof-language checks: weaker inputs, exact limits

These modules are standalone Lean 4.19 audit snapshots. Run individually with `lake env lean finite-witness-six-pass/File.lean` from the binary package root. The parent ObservableDescent module contains the generic no-induction compatibility rule: a predicate can be read on states exactly when all names for the same state agree on it. A supplied usable name and decidable predicate then give an executable observation without a carrier recursor.

- **Origin reflection:** a four-state tail entering a 3-cycle passes every one- and two-step inequality and reflects successor equality on nonzero predecessors, yet depths 1 and 4 alias. The zero-predecessor case is a genuinely separate check.
- **Scoped selection:** local per-input plans replace a global roster. Boolean streams supply a strict separation by diagonalization. Enabled-leaf coverage and local tests remain necessary inputs to this executable construction.
- **Finite plans:** a typed backward table over explicit finite predecessor lists handles productive cycles without assigning a rank to each state. On a complete roster of N states, exactly N rounds suffice for all finite seed-reaching traces; an unsupported cycle does not generate a witness. The complete roster and explicit transition rows still do work.
- **Binary passing:** one binary doubling composes a trace with a genuinely rebased trace. The resulting fully expanded proof agrees exactly with unary execution. An all-ones n-bit plan expands to 2^n−1 unary witness steps; a compact description is not automatically a compact verification.
- **Observable order:** positivity is invariant exactly when a positive passage cannot return to the seed; numerical label order is invariant exactly when names do not alias. Forward reachability can stay a total preorder even when numerical order fails.
- **Adaptive probes:** a verifier which only gets the length at a chosen leaf must query every leaf on the all-short input, even when future probes are chosen adaptively. This does not cover aggregate or subtree certificates.

Surviving dependencies include the concrete plan supplier, finite trace/round recursion when interpreting or constructing evidence, and verification of the chosen observations. No claim of arithmetic from no axioms or assumptions.
