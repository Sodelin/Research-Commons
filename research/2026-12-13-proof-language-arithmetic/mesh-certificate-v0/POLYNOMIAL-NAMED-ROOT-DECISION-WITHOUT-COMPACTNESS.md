# Rational-polynomial decision without a finite-cover assumption

The existing executable raw denominator decision now has a complete interpretation in the current centered-name representation. Its exact rational zero gives a constant center whose full named image agrees with zero. Its bounded root gives a canonical centered name whose full image also agrees with zero. The latter conversion uses original representatives only inside negations, where a positive sample-selection principle is not required. Its verified guard gives a positive uniform separation from zero at the same reciprocal bound, which gives ordinary and completed-endpoint quotient FTC for all numerator lists.

For an arbitrary finite raw rational-coefficient polynomial row on an ordered rational window, absence of an actual centered named zero is equivalent to uniform named separation **and** to pointwise positive named apartness. The old raw decision itself emits the verified guard under this absence condition, with no generic compactness premise. On a nondegenerate window this is also equivalent to existence of a finite pruned Bernstein certificate. These theorems concern this polynomial class and this centered-name representation, not arbitrary continuous functions; rational-only positivity still fails, as in the earlier Pell example.

- [Exact rational zero to the full named image](BernsteinConstantZero2200.lean)
- [Existing executable guard to original ordinary and completed FTC](ExecutableRawFTC2200.lean)
- [Original bounded root to the canonical named zero](BernsteinBracketNamed2200.lean)
- [Exact no-zero criterion and the original computed guard](PolynomialDecisionNamed2200.lean)

Lean 4.19 independently replayed all four modules and ExecutableRawDecision1945 with exit 0. The original runner and all main new declarations use propext and Quot.sound, not Classical.choice or sorryAx. No runtime change or speed guarantee: a 20-second smoke run including a nondegenerate constant case did not finish, while the zero and point-window cases returned promptly.
