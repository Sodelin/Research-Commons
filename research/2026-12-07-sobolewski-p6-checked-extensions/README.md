# Lean-checked companion results for Sobolewski Problem 6

The [original public proof](https://github.com/Sodelin/Research-Commons/blob/cc837c80a0379bf1b4de0ff235de1812ea82d44f/research/2026-12-07-sobolewski-p6-anchored-doubling/README.md) answers [Sobolewski’s Problem 6, arXiv v1](https://arxiv.org/pdf/2204.05287v1#page=28). The following are separate, AI-assisted mathematical extensions. They do not change the original statement or claim priority or independent human review.

1. **Matched starts and arbitrary repeated doubling.** For a binary pattern ending in zero under the author’s convention, compare the progression at start a and positive step d with the one at start 2^k a and step 2^k d for any natural k. Sum the successive suffix-hit corrections modulo two and compare them to the correction at the starting term. Either the correction never changes, or its first change occurs at a positive index at most the suffix modulus. In the second case the lengths agree exactly if the original progression already changes color strictly before that index. The formal theorem handles both mixed and all-zero patterns. A concrete negative control is v=00, a=1, d=9 and k=1. See [P6Shifted.lean](P6Shifted.lean).
2. **All-start reduction, not an all-start classification.** For any finite length, a monochromatic progression at step 2d exists iff one exists at step d in either the original coloring (odd starting positions) or its suffix-mask modification (even starting positions). Given an exact finite maximum at d, equality after doubling is equivalent to excluding a longer run in the modified coloring. This reduces Problem 5 for zero-ending patterns; it does not settle Problem 5. See [P6ToP5.lean](P6ToP5.lean).

## Reproduction and receipt

Use official Lean 4.33.1, revision 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Extract the Lean code block in the linked original public proof to `P6Headline1200.lean`; leave the trailing newline. In a clean directory with these three source files and the toolchain on PATH, run:

```sh
export LEAN_PATH=.
for m in P6Headline1200 P6Shifted P6ToP5; do
  lean -j 1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit
  leanchecker "$m" || exit
done
```

Fresh source and independent kernel replay: base and both companion modules exited 0 on December 7, 2026. These exact files have SHA-256:
- Base: `3a140f70e1946c9239449559720db903044b995edd09aeb83689312b722939a1`
- Shifted: `1b9f90d4ebd4eb746b5bf3fdc711fe029f22ca84fd909a32cd9435fdc98a41e3`
- P5 reduction: `88abd5937eea0a7a990b0f38b5bfb230b2f627ab995d52043536bb420f6961b2`

The companion headlines print only propext, Classical.choice and Quot.sound; the negative control prints propext and Quot.sound. No external solver or Mathlib dependency. Agreement densities, arbitrary-base generalizations, and the newer mixed-pattern correction-state reduction are not assertions of this package.
