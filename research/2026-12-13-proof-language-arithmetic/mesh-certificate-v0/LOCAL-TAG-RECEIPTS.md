# Local checks replace the global Lipschitz condition

Nolan Downard's derivation-language project. Builds on [raw finite secants](RAW-SECANTS-AND-SPLIT-CHANNELS.md).

## Lean-checked result
[TagReceipts.lean](TagReceipts.lean) removes the globally coherent Lipschitz sampler record from the finite slope theorem. It accepts a raw rational sampler on a chosen grid, a positive-width window, a target rational height and two cleared integer inequalities at each actual selected tag. It proves the requested precision for the raw prefix secant. The proof adds the weighted lower bounds and the weighted upper bounds separately and cancels the shared prefix. It needs no off-tag control and no completed accumulation. For a sequence, it is enough to have these receipts eventually at each requested precision. This moves the obligation to local data; neither the receipts nor universal grid coverage are manufactured from a finite check.

Stock Lean 4.19.0 accepted the source locally. SHA-256 `fb46bb4ffd79352c22c0a30bdbe5a38e2aceb4504d74564e96029288d60fa74d`. Included axiom reports are explicit.

## Companion hand checks from the six-lane pass
- Ordinary anchored differentiation need not control all nearby two-point secants. Take disjoint shrinking triangular tents, at dyadic centers approaching zero, whose widths are much smaller than their distances to zero. Their relative height tends to zero at the base, but each tent side keeps a fixed slope. This survives global Lipschitz continuity.
- An exact sorted adjacent-triple condition controls every subsecant in a short common window: the full slope is a length-weighted average of the subsecant and its two complementary slopes. On a finite sorted grid, for each middle point the eligible right endpoints form a prefix, so testing its minimum and maximum slope replaces testing every right endpoint. The finite comparison count drops from cubic to quadratic.
- For a named real center, compatible adjacent dyadic edge bounds on cofinally fine levels telescope into two-point bounds. One tested level per tolerance, without compatibility and cofinal coverage, is not sufficient.
- A discrete product rule using endpoint averages is an exact telescope. If one uses left endpoints instead, the omitted term is the sum of products of the two increments, which vanishes under a suitable joint regularity bound, not on arbitrary paths.
- At an already witnessed separation from zero, reciprocal output intervals can be built from rational input intervals. Gap witnesses, rather than inability to prove zero, are the operative data.
- For convex samplers the exact worst midpoint-to-tag error per cell is the width times the higher endpoint height minus the midpoint height. Reflection around the midpoint proves the lower side and the convex chord proves the upper side. This offers a route to tag-independent integration without a global Lipschitz bound.

Only the first section above is a Lean verification in this checkpoint. The full real derivative bridge remains separate.
