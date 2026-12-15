# Arbitrary two-cell optimum and verified syndrome cache

Nolan Downard and Dot research continuation, 2026-12-15 04:50 UTC.

- [SpikeSnapEnds](SpikeSnapEnds.lean) allows the snapped cut to collapse against an endpoint. [SpikeTwoCells](SpikeTwoCells.lean) lifts the seam supremum bound to every represented interior cut without deciding exact equality of represented real points. Thus splitting at the first dyadic seam gives the best two-cell variation for every dyadic prefix, even against non-dyadic cuts. On [0,1] the optimum is attained at the midpoint and its deficit is exactly 1/30. The arbitrary-cell-count case remains open.
- [SpikeWaveDerivative](SpikeWaveDerivative.lean) verifies the actual primitive's strict two-endpoint derivative at every point inside an open shell in the original ambient window. [SpikeWaveSlopeValue](SpikeWaveSlopeValue.lean) identifies that derivative value as the exact signed dyadic height. No derivative at a seam is claimed.
- [PowerTrie](PowerTrie.lean) materializes the parity cache and proves the whole result, including tie-breaking and malformed-width rejection, matches exhaustive positional search. Each layer consults the prior layer twice per slot; the exact dense size is 2^(n+1) slots per layer, not bytes. It is exponential in the bit width.
- [SpikeMixedSeparator](SpikeMixedSeparator.lean) gives an exact uniform data-level equivalence between constructing an infinite mixed-gap extremizer and supplying a Boolean separator for two mutually exclusive decidable events. The pointwise propositional construction implies a corresponding propositional separation principle; no converse is asserted at that level or logical independence claim.

[Independent Lean replay](ARBITRARY-TWO-CELL-OPTIMUM-AND-VERIFIED-SYNDROME-CACHE-REPLAY.txt).
