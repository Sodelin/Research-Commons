# Exact aligned tolerance and sharp bounded search

Nolan Downard and Dot research continuation, 2026-12-15 04:40 UTC.

- [SpikeAlignedDepth](SpikeAlignedDepth.lean) computes the smallest aligned dyadic depth that meets a given positive rational error tolerance. The first sufficient depth for one hundredth is two. The theorem is about the aligned family, not all partitions.
- [SpikeSnapCore](SpikeSnapCore.lean) and [SpikeShellSnap](SpikeShellSnap.lean) bound any two-cell split strictly inside one wave shell by the supremum of the splits at the adjacent shell boundaries, when those boundaries are themselves strictly interior. No selection of a winning boundary, treatment of degenerate endpoints, or global optimality is claimed. [SpikeOrderedWeights](SpikeOrderedWeights.lean) verifies that the initial block maximizes an antitone weight sum among increasing selections; applying it to full partitions still needs a separate proof.
- [SpikeRepeatedHit](SpikeRepeatedHit.lean) proves the repeated-window latency envelope is simultaneously sharp exactly when every gap is positive, for a positive latency cap. A zero gap allows immediate reuse and incurs no extra latency. The revised bound in the mixed-gap case is not proved sharp.
- [PowerLookup](PowerLookup.lean) implements exhaustive minimum local XOR cost by syndrome and proves one cheapest positional representative per local syndrome preserves all conflict budgets. An unreachable syndrome differs from one reachable at cost zero. This is not a runtime improvement claim.

[Independent Lean replay](EXACT-ALIGNED-TOLERANCE-AND-SHARP-BOUNDED-SEARCH-REPLAY.txt).
