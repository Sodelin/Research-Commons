# Off-center identification of differentiated Taylor series

## Result

`CoefficientPole.ActualDerivativeLimit0210.atRoot` starts with the existing certified denominator root and exact-order hypotheses. It constructs one local chart. At every completed named point in that chart, the separately constructed derivative jets converge to the Horner quotient-rule name of the **regularized** rational function, and the generic completed sequence limit agrees with that name. `certified` gives the same conclusion on an existing derivative-series chart. Neither requires a separately supplied late-error hypothesis.

## What discharges the earlier premises

- `DerivativeChartGuards0210.fromChart` recovers unit displacement and the guard on the evaluated denominator directly from the existing head guard, coefficient mass and quarter contraction. No additional contraction is introduced.
- `DerivativeJetGeometric0210.bound` uses the exact differentiated remainder. A single geometric error budget works over all truncation orders and all rational samples in the guarded chart; `boundWithDegrees` allows uniform upper bounds on list lengths.
- `GeometricErrorCongruence0210.congr` preserves the error inequality under cross-fraction equality of either representative, without a canonicalization procedure.
- `ActualDerivativeLimit0210.onChart` is the transport interface. `certified` supplies the guards and uniform bound; `atRoot` obtains the chart from the earlier root/order certificate.

## Scope and verification

This is equality of completed names with the quotient-rule expression, not yet a theorem establishing differentiability by completed two-point secants throughout the chart. It does not assert differentiability of the original singular quotient at a pole or a theorem on integrating the series term by term.

Lean 4.19.0, commit `6caaee842e94`; every file below independently replayed with exit 0 in the displayed order. The principal theorem receipts list `propext` and `Quot.sound`, without `Classical.choice`. The budget nonnegativity lemma lists `propext` only.

- [GeometricErrorCongruence0210.lean](GeometricErrorCongruence0210.lean): `56c5963c9af0b188e56e63f85a3b934577aaa26f4256ecf484cf773c8a8aecd7`
- [DerivativeChartGuards0210.lean](DerivativeChartGuards0210.lean): `96e7fcf46a3092df66e208dddd89b9cf0c47df826596e9d0129f0af4f65aaf19`
- [DerivativeJetGeometric0210.lean](DerivativeJetGeometric0210.lean): `2a73ce26a5d798b3b371ab460b59fdd0e08271cae8eb156aa46879209c96d646`
- [ActualDerivativeLimit0210.lean](ActualDerivativeLimit0210.lean): `a531a46709b3f201b520f1d605f268af44adc8751e8b8cf727168df811a15867`
