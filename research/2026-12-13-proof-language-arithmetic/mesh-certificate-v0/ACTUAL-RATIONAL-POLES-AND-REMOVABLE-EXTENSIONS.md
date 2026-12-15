# Actual rational poles and removable extensions

For finite rational polynomial rows with a nonzero polynomial denominator, work in any strictly ordered closed rational interval and at any completed name centered in it. Use the exact gcd reduction in [the preceding checkpoint](EXACT-REDUCED-QUOTIENT-FTC-ADMISSION.md).

- If the reduced denominator vanishes at the name, the **original quotient** exceeds every fixed magnitude at all sufficiently close rational readings where its original denominator is nonzero. Original-domain readings exist at every precision, including when the name is on the boundary. This is absolute divergence, not a universally signed or two-sided limit.
- If the reduced denominator has a checked uniform nonzero guard on the local interval, the punctured original quotient converges to the reduced quotient there. This includes holes in the original domain; it does not assign a value to the original expression at a zero denominator. This guard hypothesis is explicit.
- Neither statement has a supplied sampler, search-orientation preference, temporal model, or classical choice. A strict rational neighborhood is extracted from the cut. Exact root-panel coverage lets us find an available rational reading in any such neighborhood by finitely refining the interval away from each root class. The rational-reading relation concerns all available readings, not just those found by that existence proof.
- The key algebra is quantitative: the coprime Bézout certificate supplies a fixed numerator margin at the same name while the denominator becomes arbitrarily small. Pointwise ratio equality on the actual original domain transports the growth back before cancellation. There is no claim about improper integrability.

Checked regressions: at 1, \(1/(x-1)^2\) grows positively on both sides; \(1/(x-1)^3\) grows with opposite signs. The exact inputs are \(1\pm1/d\). An actual common-factor cubic cancellation yields a finite reading of 2, while partial cancellation still leaves a genuine pole.

Lean 4.19.0 (6caaee842e94), exit 0 for all six files. Main declarations depend on `[propext, Quot.sound]`, with no `Classical.choice`, `sorryAx` or native decision axiom.

```text
09d866785c41e9bef70fab982d309c97e151a37c0baa043d564d1df06fa21bbf  ResidualNumeratorApart2330.lean
b3f3297d94f39290686f29fc141079d5c799cabb809d05bfa4ef73c1890843bf  ReducedPoleGrowth2330.lean
46cdd62e73742994ad88f4f85de98f94d7d2e8383d96805ee19f5aae13133a68  RationalCancellationRead2330.lean
3956ac3a37868b2c25df5722e6f31c945145be18035900b3c4200b60b58425c1  ReducedCompletionAgreement2330.lean
9dfe271085e502c10223808b2952daf53074a0031e94d67889aae359771bcd7b  ActualQuotientSingularity2330.lean
6c7b189a83188fba75bcff1afeda200c18e6300ab3c0d4037c6b040ce26e052f  HigherPoleAudit2330.lean
```
