# Closed-window calculus and positive obstructions

**Calculus.** [TubeRestriction](TubeRestriction.lean) takes a single supplied Cauchy whole-window integral and provides a common convergence threshold for all positive represented subwindows. [TubeOriented](TubeOriented.lean) constructs signed accumulation differences for all represented endpoint pairs without requiring a decision of their order; coincidence gives exactly zero, not a fake zero-width solid partition. [TubeCalculus](TubeCalculus.lean) derives the forward derivative from local coherence, including the one-sided boundary cases. A secant still needs a nonzero span. No preassigned primitive, global continuity, or separate subinterval-integral supply is assumed.

**Turns.** [TurnAlternative](TurnAlternative.lean) certifies either a common rational open hemisphere or an explicit robust cyclic triple. The finite inspection is always sound and is eventually decisive on fully pairwise short input. On inputs with antipodes it may be inconclusive; adjacent shortness alone is not the premise.

**Suffix panels.** [SuffixPrune](SuffixPrune.lean) gives an exact minimum-distance recurrence for arbitrary fixed physical suffix panels. It records a distance for a chosen closest shared-container pair and prunes a dominated row; one recorded distance per elimination does not itself imply a running-time bound. A binary divisor-three fixture shows why checking just owner edges can overstate distance. It is not a solution to optimal panel design.

[Independent Lean 4.19 replay](CLOSED-WINDOW-CALCULUS-AND-POSITIVE-OBSTRUCTIONS-RECEIPT.txt): 55 named probes, no reported axioms. Scope is the named declarations, not every subsystem or the checker rules.
