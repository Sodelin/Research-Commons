# Original quotient sign and two-sided local rate

December 16, 2026, 01:45 UTC. Nolan Downard and Dot. Builds on the [exact leading scale](EXACT-LEADING-SCALE-OF-THE-ORIGINAL-QUOTIENT.md).

For numerator order l and denominator order k at a completed denominator root, the original quotient has the leading coefficient's sign on the right. On the left it has the same sign when the magnitude of l−k is even, and the opposite sign when it is odd. The sign rule is stated on whichever side a separating cut certifies, not as an assumption that both sides lie in the chart. Live numerator and denominator suffice to derive both orders.

Separately, one chart and two positive constants give two-sided magnitude bounds on the original quotient's sufficiently late independent rational readings at all nearby apart completed endpoints. The power is the same on both sides: magnitude is comparable to |h| raised to the signed exponent l−k. A negative exponent gives pole growth, a positive exponent gives decay, and a zero exponent is bounded above and below away from zero. These are local statements and do not claim a global continuation.

- [Original sign](LaurentOriginalSign0145.lean), including the two sign cases and derivation of both orders.
- [Net exponent recoding](NetPowerRecode0135.lean), [late recoding](NetParityLate0145.lean), and [parity transport](LaurentNetParity0135.lean). No assumption that an arbitrary rational approximation is the root.
- [Magnitude arithmetic](LaurentMagnitude0145.lean) and [original pointwise magnitude](LaurentRawMagnitude0145.lean) express both inequalities with exact cross-multiplication.
- [Completed-endpoint magnitude transport](LaurentNetMagnitude0145.lean), including `atRootRaw`: the certified nonzero scaled value rules out a zero raw denominator at the relevant readings, so no extra raw denominator guard is supplied.

Root replay: Lean 4.19.0 (6caaee842e94), exit 0 for all seven modules. Main declarations use `[propext, Quot.sound]`, no `Classical.choice`.
