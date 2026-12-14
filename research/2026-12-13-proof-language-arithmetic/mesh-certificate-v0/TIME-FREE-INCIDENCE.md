# A grid of receipts, not a sequence of steps

Research note for Nolan, 2026-12-14. [Kernel-checked interface](TimeFreeIncidence.lean).

## What the checker reads

The grid is supplied as a collection of distinct **edge occurrences**. Each occurrence has a key identifying its geometric edge, a receipt identifying the reading on that edge, and two endpoint roles. Two occurrences may have the same key without being the same occurrence. That distinction preserves multiplicity without imposing any order of processing.

For the interior, supply two maps between the two roles. The checker verifies three local claims: the maps undo each other, partners share the same edge key, and they represent the same reading in opposite roles. Boundary occurrences are separate and are left as supplied. The checker can inspect any occurrence directly. It does not request a start, a successor, a mesh history, or a schedule.

## The deduction

Fix any edge key. Sending an occurrence to its partner stays inside that key's class, and taking the partner back recovers the original occurrence. The paired interior therefore has exactly the same inventory in both roles, key by key. Keep the unmatched boundary inventory. This statement makes sense even before we assign numbers to receipts.

The Lean result works for arbitrary occurrence types. It constructs the key-specific correspondence directly from the supplied maps and proves that adjoining an unchanged boundary preserves it. A common interpretation of the two matched keys yields the same value in either role. These declarations have no printed axioms. They require no numeric addition, subtraction, scaling, order on occurrences, or induction. They do require types, endpoint- or receipt-key agreement, a role distinction, and the supplied inverse maps.

## What endpoint agreement does not prove

Two segments may have the same endpoints but different receipts. The coarse reciprocal midpoint receipt on the interval from one to three is one; the two half-edge receipts together are sixteen fifteenths. That is an exact arithmetic difference, not an issue of which incidence is visited first. Use the same atomic receipts on both sides, or certify their semantic agreement or discrepancy. See [the checked midpoint identities](MidpointRatio.lean).

Likewise, start and finish alone do not recover the winding of a closed path. The [crossing receipt](ExactCrossing.lean) retains information from the ordered endpoint roles of each segment. Those roles are local labels; they do not impose a global processing order.

## Where numerical interpretation enters

A collection of paired incidences is not automatically a numerical integral. Ratios can describe individual readings, and nested copies can align their ports; neither fact alone supplies the law for accumulating signed contour contributions. If we later give the receipts values in an additive system, related occurrences have equal readings and cancel in opposite roles. That interpretation may use an algebraic aggregation law, but it need not prescribe any order of evaluation if the operation commutes. Earlier numeric summation lemmas used induction to prove their laws; the matching certificate does not call those lemmas.

The distinction is between checking a supplied grid and proving that a grid with the right coverage and error guarantee exists for any requested precision. [Direct grid coverage and neighbors](DirectTriangleGrid.lean) already avoid recursive geometric construction in one family. Connecting the exact finite incidence certificate to the full reciprocal contour still needs the separately stated analytic bridge. There is no assumption of zero contour, nor a claim that endpoint matching alone provides it.

Lean 4.19.0 (6caaee842e94), clean exit 8b1ee9. SHA-256 of TimeFreeIncidence.lean: 426582604efc9dc1fc980a1b755a338f436ed9bba5f14e7dfd17f0b38f778943.
