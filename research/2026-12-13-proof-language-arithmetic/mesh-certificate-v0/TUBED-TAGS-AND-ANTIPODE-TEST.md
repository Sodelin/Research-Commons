# Tubed tags, open semicircles and fault coverage

**Calculus.** [TubeFTC.recover](TubeRecovery.lean) works on every positive rational window. At each selected tag an independently supplied family may witness a rational value in a prescribed precision tube. A joint uniform short-secant hypothesis implies the needed Cauchy behavior, tag coherence and continuity. Strict cuts of these mesh sums agree with the endpoint increments. No assumed integral, chosen evaluator or prior Cauchy property is required. The witnesses are logical, not executable stopping certificates; this pass does not extend the result to represented meshes or remove the uniform secant hypothesis.

**Turns.** [TurnHemisphere](TurnHemisphere.lean) characterizes the short-edge domain by coordinate apartness from the antipode, equivalently a rational unit witness for one open semicircle containing both directions. A constructive finite snapshot test produces the reference when it passes. Exact antipodes remain excluded. No angle or quadrant oracle is needed.

**Arithmetic readout.** [SuffixCover](SuffixCover.lean) reduces single-flip detection to covering every retained owner edge. An uncovered edge yields an explicit collision with a genuine signature. A finite owner/length ticket model preserves the criterion for each extra width. If only original queries may be retransmitted, each must be repeated. This is detection, not correction, and the optimization statement allows repeated tests.

**Verification.** The eight sources passed independent replay under Lean 4.19.0. [Receipt](TUBED-TAGS-AND-ANTIPODE-TEST-RECEIPT.txt): 62 named probes, no reported axioms. This audits those declarations, not Lean's foundational rules or every other module.
