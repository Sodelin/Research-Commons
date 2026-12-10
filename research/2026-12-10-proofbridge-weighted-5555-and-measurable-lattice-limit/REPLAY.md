# Verification and replay

Run from this directory with Node.js and a compatible Lean 4.19.0 installation. No packages or network required for these source replays.

```bash
sha256sum -c SHA256SUMS
for k in three four; do
  stem="5555-nonzero-tier-size-${k}-complete"
  node "$stem-census.js" > "/tmp/weighted-5555-${k}.json"
  node "$stem-label-replay.js" "/tmp/weighted-5555-${k}.json"
done
lean --version
lean WeightedProfileGuards.lean
```

Use an isolated working directory or unique scratch output names for concurrent runs. The census writes counters to stderr and the full candidate array to stdout. Each label check verifies equality against the array it embeds before checking labelled incidence.

| Branch | Tier inventories | Individual templates | Pair capacities | Strict-positive charts | Label prefixes |
| --- | ---: | ---: | ---: | ---: | --- |
| 3 | 31,448 | 2,713,058 | 949,795 | 2 | 7 / 1 / 0 |
| 4 | 73,575 | 3,910,204 | 430,938 | 17 | 78 / 0 / 0 |

The exact census uses integer arithmetic and exact strict-positive mass tests; no sampled weights or approximate rank comparisons. The geometric case reductions, placement assumptions, and link to the earlier branches are hand arguments checked separately.

Lean 4.19.0 (commit 6caaee842e94) checked the packed-fibre inequality, existence of a two-label fibre at the stated budget, common tier-slot cap, cancellation of a single unmatched integer balance, and a determinant guard for two projections on integer coordinates. The signed-tier mass cancellation and two independent projections use the corresponding field identities in the hand proof. This does **not** kernel-check the enumerators, the tier classification, real geometry, or the continuum results.
