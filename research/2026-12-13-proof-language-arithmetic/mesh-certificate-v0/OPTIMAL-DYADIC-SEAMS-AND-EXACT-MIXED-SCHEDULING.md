# Optimal dyadic seams and exact mixed scheduling

Nolan Downard and Dot research continuation, 2026-12-15 04:45 UTC.

- [SpikeSeamOptimum](SpikeSeamOptimum.lean) and [SpikeSeamUnique](SpikeSeamUnique.lean): for every dyadic prefix and any prescribed number of strictly ordered internal dyadic seams, the first consecutive seams are the unique maximizer of captured variation. Skipping any one strictly reduces the result. The exact lower deficit at that budget is the previously computed geometric fraction. The proof compares arbitrary ordered seam selections, not arbitrary cuts between seams.
- [SpikeSeamChain](SpikeSeamChain.lean) constructs the seam partitions and proves their cut-level bounds. [SpikeShellNormSum](SpikeShellNormSum.lean) identifies one shell's exact variation with the sum of the two adjacent signed tail magnitudes; [SpikeSeamStrict](SpikeSeamStrict.lean) gives strict decrease and transports it across sums.
- [SpikeMixedHit](SpikeMixedHit.lean): the corrected latency envelope is constructively attainable on every finite prefix for mixed zero and positive gaps. One infinite witness works given decidable membership of the full blackout union. The separately labeled unrestricted theorem uses classical axioms. The axiom-free finite-prefix obstruction rules out determining even one specified witness bit from a finite all-zero prefix; it is not a logical independence claim.
- [PowerUpdate](PowerUpdate.lean): after prepending one row, update exact minimum local syndrome support from the old probes at the target and at its XOR with the new row. The returned positional mask is the exhaustive optimum with exact tie behavior. No end-to-end runtime comparison is claimed.

[Independent Lean replay](OPTIMAL-DYADIC-SEAMS-AND-EXACT-MIXED-SCHEDULING-REPLAY.txt).
