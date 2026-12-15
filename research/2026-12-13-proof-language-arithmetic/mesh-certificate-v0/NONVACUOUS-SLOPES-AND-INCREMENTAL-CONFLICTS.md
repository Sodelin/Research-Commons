# Nonvacuous derivative tests and incremental contradictions

This checkpoint builds on [untagged endpoints and earliest contradictions](UNTAGGED-ENDPOINTS-AND-EARLIEST-CONTRADICTIONS.md).

- [SpikeDerivativeUniqueness.lean](SpikeDerivativeUniqueness.lean): if any two neighborhoods of the center share a tested span, the represented strict derivative, when it exists, is unique up to agreement of its cuts. An empty neighborhood makes the unguarded derivative predicate hold for every candidate. Every strictly exterior center supplies such an empty neighborhood.
- [SpikeSpanActivity.lean](SpikeSpanActivity.lean): shared spans exist exactly for centers in the original **closed** window of positive width. Both endpoints are included. At the constructed wave's accumulation endpoint, this makes the previously derived zero slope a nonvacuous and unique derivative; it is not just a consequence of an empty set of tests.

- [PowerLive.lean](PowerLive.lean): feed rows chronologically with one current sparse store, rather than supply the previous whole trace. Its verdict and positional mask match the honest archival replay. At zero-based failure index j it has consumed exactly j plus one rows; later rows cannot change the terminal state. On clean prefixes the current table has exactly two to the augmented rank entries. This is a live table size, not a bound on total bytes, transient allocation, or time.
- [SpikePeakGraft.lean](SpikePeakGraft.lean): with an integrable same-field extension, strictly single-sign subwindows, and a new shell opposite to the old prefix, a new outer peak fits exactly when the new shell magnitude strictly exceeds twice the old prefix magnitude. The resulting constructor can be repeated with those premises; it does not itself produce arbitrary field data.

- [SpikeClipCriterion.lean](SpikeClipCriterion.lean): for a crop strictly between two existing outer seams of any `PeakLadder`, the necessary sign opposition follows from the original ladder. Retaining a shell of magnitude more than twice the inner prefix is necessary and sufficient for both strict peak recovery and the shell norm identity, and then supplies the cropped ladder.

[Independent replay](NONVACUOUS-SLOPES-AND-INCREMENTAL-CONFLICTS-REPLAY.txt) records the compiler, exact source hashes, 21 axiom-free theorem checks, and runtime regression outputs. These are scoped results, not claims of a full FTC or an assumption-free foundation.
