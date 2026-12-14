# Four 6.3 capability lanes and a fresh matched proof

All experiments started from the public pin `1497d665582f423ec22b934a603fff86cc2540b8`. Native Lean 4.19.0, commit `6caaee842e94`. These are project tests, not a model ranking or usage-meter experiment.

## Four independent 6.3 Astra lanes

The worker answers were frozen before sharing. Afterward, the reasoning and build workers replayed each other's proof, synthesis replayed the audit, and audit stress-tested the source-composition proposal. The coordinator independently replayed all main Lean artifacts.

| Capability tested on live work | Frozen result | Still needed |
| --- | --- | --- |
| Mathematical reasoning | [DiamondCrossReading](../DiamondCrossReading.lean) proves both sides of the normalized independent-grid comparison, uniformly in odd/even resolution and separate stocks. [Both endpoints](../DiamondEndpoints.lean) is a post-freeze corollary. | A cofinal threshold transfer, not just one comparison band. The matched pair tests this separately below. |
| Lean engineering | [CellStock](../CellStock.lean) constructs exact width-weighted cell receipts in one positive stock for all three independently meshed sides, including repeated nodes. Peer replay found no hidden positive-width or shared-coordinate-denominator restriction. | Guarded meshes, grid protection, and fineness remain. Arbitrary nonuniform polygons and an efficient small stock are outside scope. |
| Adversarial audit | [RayAudit](../RayAudit.lean) proves an exact three-edge guarded example, minimal for nonzero actual crossing count, where discarding axis endpoints flips the result from nonzero to zero. [StrictSplit](../StrictSplit.lean) shows that the weaker test would invalidate the loop identity. Synthesis independently replayed it and checked minimality for the altered count too. | Not a defect in the actual half-open convention or theorem. |
| Multi-source research | Synthesis connected the exact slit roster, midpoint stock, polygon comparison, and diamond band; it identified the missing cofinal margin and signed transfer. Independently compared 14 source hashes and checked 8,320 cells for a bounded integer fixture; also replayed the audit in Lean. | Finite checks are not the universal proof. Audit required an explicit quantifier conversion, plus a non-definitional induction converting the two finite-sum encodings. |

Acceptance standard: named target or exact partial theorem, independently checkable evidence, no buried assumptions, and a clear downstream handoff. Each lane met its scoped target or explicitly reported the bridge it did not prove. The coordinator’s [Lean oracle fixtures](../BenchmarkOracles.lean) verify both orientations, retracing, double winding, and different finite diamond resolutions. They are regressions, not proofs of general contour behavior.

## Matched pair: the previously missing diamond threshold adapter

Fresh GPT-6.2 Astra and fresh GPT-6.3 Astra had the same proof goal, pin, toolchain and high reasoning effort, with no shared peer output. Both results replayed independently, exit zero.

- **6.2 Astra:** [Matched](astra62/Matched.lean) and [Extract](astra62/Extract.lean): both imaginary strict rational thresholds agree with scalar endpoint tests at the quarter-scaled threshold; both real thresholds are the zero tests. Its physical family ranges over any positive coordinate scale at each resolution. Positive-stock supply is proved. Main result prints `propext`, `Classical.choice`, `Quot.sound`.
- **6.3 Astra:** [Bridge](astra63/Bridge.lean) proves the same threshold identification per arbitrary fixed positive coordinate scale, with positive-stock supply at each resolution. Main results print `propext`, `Quot.sound`, without `Classical.choice`. The original namespace import conflict was avoided with a locally namespaced reuse of the relevant prior proof, not an added axiom.

The observable difference is the reported axiom footprint and the packaging of scale quantification. Both met the mathematical target. One matched example cannot establish a general winner; it also cannot identify the coordinator's model. No precise model-speed or account usage conclusions were measured.

Matched source SHA-256:
- 6.2 Matched: `dda88a04e14123b9031011cc854dbb9645b03db84dc17374346129f75c8ab193`.
- 6.2 Extract: `648beb3be90a4591c5958f128545745d6d6fa99b39f6497ce5bbd0801237b1f6`.
- 6.3 Bridge: `3cdb2bab915bbb700a3aa5ad9e8ce0742b10085ddc64e71d81a90db20e8627b6`.

Build each result in its own directory with the pinned project imports on LEAN_PATH; build Extract.olean before 6.2 Matched.lean. Do not import both results in the same module because they use the same namespace.

## Coordinator: full turn first, then half turn

[HalfTurn](../HalfTurn.lean) constructs nonvacuous actual full- and half-turn reading families at every positive resolution for a positive scale. The half turn is two adjacent oriented sides. The full turn is exactly twice that half turn, at every matched finite sample and in both strict threshold tests. Both have bands from the same construction without assuming either named constant. [SignedReadoutNames](../SignedReadoutNames.lean) shows negative winding swaps the direction of strict tests and zero winding is the exact zero test when admissible readings exist at arbitrarily fine resolutions. These are formal results about the contour reading scheme, not a claim that one notation is foundational in every theory, nor analytic completeness, arbitrary nonuniform polygon winding, or Cauchy's theorem.

Source hashes for the additional replayed artifacts:

- `BenchmarkOracles.lean`: `488fbd4a63a62ee10e834cbc4d9030b1422095b687dd12e6353ee7fa1350ec0b`
- `SignedReadoutNames.lean`: `13dc7db6065565e291f20b4181575ab4292eae632ca1ff15b45e6f31ac93bca3`
- `HalfTurn.lean`: `0a8b9d00d93d660855be8ab609d6a0ed266ca579e23bef0fceb71f74b0464133`
- `RayAudit.lean`: `838dc3e5adbe67c1b027b4dad87171eda7c6e10579776c298223118195b168b0`
- `StrictSplit.lean`: `60d7caf407eac942067e60fac65e5e4868002022ca7bf4458adea410e3afe65d`
- `DiamondCrossReading.lean`: `9f40f7007b52004fb9a9e8c9baa882435d4160b9eb123c5eba49bf2e4bfe56d9`
- `DiamondEndpoints.lean`: `05edb4ce5d3dd6d1b46b6ed95b8089d7af286502a3ca6571737d0cd4895bd78e`
- `CellStock.lean`: `17ca5cc4030ee327389b5f46a204d504428f5e6787db680a5c50b662140be2cc`
