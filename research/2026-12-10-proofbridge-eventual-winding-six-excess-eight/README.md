# The winding-six minimum is 6(a+1)+8 for every integer a ≥ 10

Use the ordered offsets `0, 1, a, a+1, a+2` and the signed profile `(6a, -6(a+1), 0, 6, 0)`. Among simple connected alternating cycles, the minimum number of row vertices is exactly **6(a+1)+8** for every integer **a ≥ 10**. Hence the eventual excess is **κ₆ = 8** at fixed winding six. This is not a theorem for winding varying with the gap, another offset menu or signed profile, or a ≤ 9.

The [main closure proof](proofbridge-2026-12-10-2015-five-offset-gap22-C6-disk-tree-indexed-README.md) packages the symbolic reductions, transfer in the gap parameter, and exact finite integer checks. The earlier [even saturation bound](https://github.com/Sodelin/Research-Commons/blob/99783bdbe15eca6ca581962f38939caed78a5b8e/research/2026-12-10-proofbridge-unrestricted-radial-even-windings-and-6555/even-saturation.md) excludes excess at most six. To exclude seven, the seam maps preserve the signed profile in the new gap and the paired crossing signatures. Gap 24 is sufficient for the ordinary and five-crossing census; gap 22 suffices for the last exceptional six-crossing templates. The [explicit upper family](https://github.com/Sodelin/Research-Commons/blob/36ccbc1ef6d880b44e945d13ff4ce28080aae33c/research/2026-12-10-proofbridge-calibrated-stability-polytope-inverse-and-kappa5/two-winding-return.md) attains excess eight uniformly.

Other pinned dependencies: [gap insertion and contraction](https://github.com/Sodelin/Research-Commons/tree/959b0be914fa87fb9aa07f9e52e23cc95c63cc48/research/2026-12-10-proofbridge-sharp-summaries-gap-stabilization-and-6555-closure), [ordinary/three-mark pruning and all-gap two-up exclusion](https://github.com/Sodelin/Research-Commons/tree/79ff82e68d79998ae44b02fe95c1ffd56a2cd4ae/research/2026-12-10-proofbridge-cap-free-simplex-quartic-and-winding-six), [annular/down-rigid screens and exact local port geometry](https://github.com/Sodelin/Research-Commons/tree/978c488a3d5bfcb7fb9194fad81e6b68edf71de4/research/2026-12-10-proofbridge-exact-gap-twelve-winding-six), and [ordinary port geometry](https://github.com/Sodelin/Research-Commons/blob/003ac637a7bd4c94470e44f09a5e603cfe6aabac/research/2026-12-10-proofbridge-exact-gap-thirteen-winding-six/proofbridge-2026-12-10-2000-five-offset-gap13-exact-README.md). The local symbolic adjacent note provides the directional anchor table; the lower proof does not require its proposed general chart sufficiency or any claim about unsearched chart families.

## Replay

Every terminal summary was independently replayed from exact canonical SHA-256 bytes on Node 24.22.3. The four runs are:

```sh
node --expose-gc --max-old-space-size=440 proofbridge-2026-12-10-2000-five-offset-gap24-ordinary-C5-compact.js
node --expose-gc --max-old-space-size=440 proofbridge-2026-12-10-2000-five-offset-gap24-T-up-C5-compact.js
node --expose-gc --max-old-space-size=440 proofbridge-2026-12-10-2000-five-offset-gap24-exceptional-C5-no-up-indexed.js
node --expose-gc --max-old-space-size=440 proofbridge-2026-12-10-2015-five-offset-gap22-C6-disk-tree-indexed.js
```

Require the asserted closing outputs: **716, 68, 1,448, and 309** records respectively, with zero surviving candidate and zero unresolved cap. The gap-22 count is across eight necessary one/zero-up templates; the two two-up templates were excluded by the independent hand lemma. Merely exiting with code zero is not enough. The bundled disk atlas can separately be replayed using plain `node`; it is not a substitute for the terminal checker.

Verification status: hand reductions and exact finite integer replay, independently reviewed. The all-gap theorem is **not** Lean formalized. The previously released gap-12 Lean receipt only checks its literal upper witness.
