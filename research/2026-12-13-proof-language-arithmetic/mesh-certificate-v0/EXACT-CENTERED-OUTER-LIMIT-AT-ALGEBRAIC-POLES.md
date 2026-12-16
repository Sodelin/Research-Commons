# Exact centered outer limit at algebraic poles

Lean 4.19.0 (6caaee842e94), 2026-12-16 00:25 UTC pass. All eight sources independently replayed with exit 0.

- [ExactCenteredOuterLimit0025.lean](ExactCenteredOuterLimit0025.lean), `atRoot`: at a certified named root of a live denominator and known intrinsic order, localize to one strict rational window. For each accuracy choose one outer cutoff, uniformly for **every** sufficiently close rational input in the original denominator domain. Complete the displacement at each fixed input against the named center. The resulting supplied Cauchy name is close to the stocked leading-coefficient name. No supplied pairing strategy or universal common rate for the center approximation is needed.
- [FixedPoleReading0025.lean](FixedPoleReading0025.lean): fixed evaluation point, closed by polynomial displacement and fixed guarded scale; equivalent center names agree.
- [SynchronizedThreshold0025.lean](SynchronizedThreshold0025.lean), [SynchronizedTerminal0025.lean](SynchronizedTerminal0025.lean), and [IteratedLeading0025.lean](IteratedLeading0025.lean): uniform outer stopping criterion, inner cutoff may depend on the sample, and cofinal supply of actual punctured inputs on the guard-certified window.
- [SynchronizedNameInvariant0025.lean](SynchronizedNameInvariant0025.lean): synchronized completions agree across equivalent center names in a common guard-certified window.
- [UnsynchronizedPole0025.lean](UnsynchronizedPole0025.lean): at the rational pole of 1/y, x=y/2 and x=−y give readings 1/2 and 2 of (y−x)/y arbitrarily close to zero. The unrestricted family is supplied but not Cauchy.

Main outer theorem and obstruction use `propext, Quot.sound`, not classical choice. Fixed-input supply and Cauchy use only `propext`. This proves the outer limit over **punctured rational inputs with exact named-center displacement**, not an unrestricted simultaneous limit or a further limit over arbitrary completed evaluation inputs, and not a quantitative power rate for an irrational center.
