# Guarded rational-function recovery and exact classifications

December 15, 2026, 06:10 UTC. Lean 4.19.0.

- [QuotientPacket](QuotientPacket.lean) proves reverse calculus for a quotient of any two rational polynomials on any ordered rational window with a uniform nonzero denominator margin. Its diagonal slope is the quotient-rule readout. The [joint modulus](FiniteQuotientModulus.lean) is constructed for all certified windows and input degrees; it is not an added hypothesis.
- A successful finite denominator certificate alone suffices for the guard. Conversely, existence of a positive uniform margin implies existence of a finite accepted tree, possibly widening the budget. This does not decide absence of a guard or cover poles, Cauchy-named real endpoints, or arbitrary integrands. A signed uniform [rational enclosure](FiniteGuardReadout.lean) is also sufficient evidence for a margin.
- [Peak-ladder classification](SpikeLadderClass.lean) characterizes all optimal semantic cut lists for any qualifying shifted shell and finite budget in the represented ladder. Every optimizer uses the full budget. Exactly one list qualifies off the threshold and two at the threshold; no fixed step ratio is assumed. Different tree bracketings are not counted as different cut lists.
- [Live proof projection](PowerPanelLive.lean) performs coordinate projection on demand and returns the identical earliest failure and deterministic shortest contradiction mask for binary rows on a valid reading. It does not assert equivalence of arbitrary malformed cross-width caches.

The six modules were replayed independently of the individual lane receipts. See the [verifier log](guarded-rational-function-recovery.log). Absence of extra Lean axioms on the named results is distinct from absence of the stated mathematical hypotheses.
