# Fixed quartic: tighter old-view gap bound and a localized raw-moment repair

For the fixed quartic and four exact profiles, [adaptive old-view peeling](old-gap-eleven-hundredths.md) rules out every nontrivial planar measurable competitor with essential Euclidean discrepancy gap at least **11/100**. A [concrete old-exact impostor](deformed-old-switch-gap-one-tenth.md) has gap at least **1/10**. These are bounds, not an exact optimal gap. The gap result relies on absolute continuity of measurable projections; it does not transfer to atomic measures.

**Clarification of the previous raw-18 statement.** [The original implication at gap 43/250](https://github.com/Sodelin/Research-Commons/blob/b7a90553b8a18cde6cb074e3b79476bd0b5da592/research/2026-12-10-proofbridge-quartic-polygon-masks-raw-sixteen/gap-constrained-eighteenth-repair.md) remains true, but is redundant: the four old profiles already suffice at that gap. Unrestricted raw-18 measurable uniqueness is open in this work. The two prior raw-16 slope intervals are unchanged. See the [previous masks and setup](../2026-12-10-proofbridge-quartic-polygon-masks-raw-sixteen/frozen-polygons-sixteenth-repair.md) and [convolution reduction](../2026-12-10-proofbridge-quartic-polygon-masks-raw-sixteen/no-old-switch-gap-one-fifth.md).

By contrast, [the localized repair](localized-high-raw-repair.md) is nonvacuous. With discrepancies confined to the sixteen specified radius-1/10 disks and added slope in [18/25,1], any single even raw moment of integer order at least 18, or absolute moment of real order at least 90, suffices. The old-exact impostor lies in this same class. Independently replayed with Node 24.22.3:

    sha256sum -c MANIFEST.sha256
    node old-gap-projection-peeling-replay.js
    node old-gap-eleven-hundredths-replay.js
    node deformed-old-switch-gap-one-tenth-replay.js
    node localized-high-raw-repair-replay.js

[Lean 4.19.0 source](LocalMassCertificate.lean), commit 6caaee842e94, checks the abstract implication from equality along a connected walk and a strict nonzero-mass orientation to vanishing mass, plus an integer bound instance. It does **not** formalize the planar geometry, projection pairing, moment comparisons, or measurable conclusions above.
