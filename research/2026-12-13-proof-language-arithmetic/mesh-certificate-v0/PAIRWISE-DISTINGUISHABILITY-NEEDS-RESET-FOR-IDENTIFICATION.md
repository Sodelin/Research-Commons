# Pairwise tests versus single-run identification

Three candidate starts look identical (dark). One action separates A from B and C while merging B and C permanently into one state; the other action separates B from A and C while merging A and C permanently. The fourth state is an absorbing bright state. Thus every pair has a distinguishing action, and two tests independently reset to the same original state identify all three starts. Neither one-action reset test is injective. But no finite adaptive decision tree on a single evolving copy identifies the original state in all cases: any first action irreversibly merges a pair. A passive initial readout adds nothing because all admissible starts are dark.

This is a small original formal fixture for a classic distinction; Edward F. Moore's [Gedanken-Experiments on Sequential Machines, Theorem 1](https://www.cs.cmu.edu/~cdm/resources/Moore1956-gedanken-experiments.pdf#page=11) already established pairwise distinguishability without a single identifying experiment. No new general automata theorem or runtime capability is claimed.

Lean 4.19.0 standalone and 1,605-module flattened active umbrella replay exit 0. Four named fixture theorems are axiom-free. This is an incremental replay, not a cold build.
```
7462ccb104a1a875bbdb5173bd2297f3f07bdaf313404af97d8596afd5dfccb5  ResetVersusSingleRun0658.lean
4870a4426d74948ad5e9da5743f2b580a2467849ccde7835813f0494268718ee  ResetVersusSingleFlatIntegration0658.lean
```
