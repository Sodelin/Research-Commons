# Local calculus, anchored turn tests and exact correction

**Local calculus.** [TubeSolid](TubeSolid.lean) proves recovery on arbitrary represented finite partitions with tags valid at every graph precision, under the stated uniform secant and dense-data hypotheses. Independently, [TubeForward](TubeForward.lean) gives the forward derivative at a represented center from pointwise local control there, with the relevant window cuts supplied and Cauchy. It requires neither a globally continuous evaluator nor a preassigned primitive (antiderivative). For the accumulated secant form the three named windows must be ready. This is not the full FTC without premises.

**Turns.** [TurnHelly](TurnHelly.lean) proves a finite family of represented unit sites fits a common open semicircle exactly when every triple through any one fixed anchor does. The earlier pairwise-valid zero-count example makes the triple criterion sharp. Finite positive witnesses can be merged without a global sign oracle.

**Arithmetic.** [PowerCorrection](PowerCorrection.lean) proves the exact cost of correcting up to t flipped replies to physical suffix tests for a radix-power modulus: each of the n informative words needs at least 2t+1 transmissions, and an explicit deterministic decoder meets the bound. This does not bound arbitrary encodings of the replies.

[TubeSigned](TubeSigned.lean) also verifies both orientations of the accumulated secant under its local readiness conditions.

All 62 named [Lean 4.19 probes](LOCAL-FTC-ANCHORED-TURNS-AND-EXACT-CORRECTION-RECEIPT.txt) reported no axioms. This audits those declarations, not the foundational rules of the checker.
