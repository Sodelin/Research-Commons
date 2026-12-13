# Lean audit: passing, induction, and construction

The parent package checks [relational seam movement](../BinaryFamily/RelationalPassing.lean) without recursion or proof-body constructors: the inputs are arbitrary wire relations, and the proof rearranges existing witnesses. [GenerationBoundary](../BinaryFamily/GenerationBoundary.lean) gives a second deduction-only result: saying every value belongs to the generated part, defined by membership in every closed predicate, is equivalent to the full induction principle. This moves recurrence out of the *definition* but not out of a claim of universal coverage. It explicitly uses quantification over predicates and makes no minimality claim for a restricted fragment.

Six independent checks, Lean 4.19:
- ConstructorMatch: synchronized comparison, a mismatch witness, and cancellation on both sides, still using the free body's constructor recursor.
- ObservationalUndo: the inverse graph is single-valued up to Match precisely when passing reflects Match. Totality needs a preimage; executable undo needs a witness-producing rule. A nonfree action can still cancel.
- PassingPrefixOrder: order carries a suffix witness; one-generator bodies can be compared by peeling constructors. Two generators give incomparable phrases under the same prefix interpretation.
- WitnessSeam: cutting and fusing typed traces are inverse, and a neutral credit/debit step can be added and cancelled. These stronger witness identities still recurse on concrete evidence.
- SignedPassingOrder: a signed gap is computed by cross-passing and invariant under equivalent representatives; normalized forms carry an order. No fixed depth of that constructor observation suffices for arbitrary matching.
- WeakGenerationModel: a seeded natural chain next to an unseeded integer chain satisfies injectivity, no return to seed, predecessor coverage and absence of cycles. It has no globally incrementing natural-valued recursor. This is why the local passing laws do not justify claiming universal arithmetic without induction or a replacement coverage principle.

Standalone audit snapshots deliberately keep their original namespaces; run individually with `lake env lean primitive-six-pass/File.lean` from the package root, rather than importing all snapshots together. The reviewed theorems in the first five print no new named axioms; the countermodel reports `propext` and `Quot.sound` for some integer lemmas, no Choice. The countermodel's induction-failure theorem has no named axioms. This is a proof-language result, not a change to any RH estimate.
