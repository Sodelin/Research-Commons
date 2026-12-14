# The theorem basis: one result, one job

This is a follow-up to the [305-file pinned replay](README.md), not a claim that all later changes were included in that original census.

## Keep the public library small without erasing evidence

1. **Core theorem:** a reusable result with its own mathematical role. For finite calculus, use `FiniteFTC.residual` for a local slope or residual band traveling to a whole endpoint, `TaggedSplit.additivity` for independent grid splits, and `BandNames.exact_iff` for when another family gives the same strict answers.
2. **Adapter:** a theorem derived from a core result under substituted arguments, without a new assumption or axiom. Keep familiar names for compatibility, but do not count them as new mathematical results. [FiniteFTCBasis](../mesh-certificate-v0/FiniteFTCBasis.lean) shows `endpoint_band` follows from `residual` at zero predicted increment, with no tactic block and no axiom dependencies.
3. **Evidence / alternate route:** hand proofs, countermodels, historic versions, benchmark reproductions, and genuinely different constructions stay searchable. They are not automatically part of the import surface. Do not merge two results from names alone or delete checked alternatives.
4. **Open bridge:** report the precise dependency. Local finite residuals and tagged sums are not yet the completed real FTC; narrowing and compactness/interval readout obligations remain. Pair arithmetic uses finite induction even where axiom reports are empty.

## Rechecked reductions

- `FiniteFTC` (five), `RationalFTC.cell_telescope` (one), and `TaggedSplit` (five) now report **no axiom dependencies** with the same public theorem statements. The first two reuse [PairArithmetic](../mesh-certificate-v0/PairArithmetic.lean); the TaggedSplit implementation preserves its original Int statements and data definitions. The older Lighter and credit/debit alternative files remain available for comparison, but are not the recommended implementation.
- A 14-module integral/slope chain was rebuilt from scratch. All 43 printed checks in that chain report no `Classical.choice` after the combined patch (28 printed it at baseline); this is not a whole-project choice census. Many still report `propext` and/or `Quot.sound`. In a traced example, automation chose a classical decidability instance while processing a conjunction; explicitly splitting the goals removes that path. This is why proof-term comparison matters more than a raw tactic count.
- [EndpointTransfer](../mesh-certificate-v0/EndpointTransfer.lean) and [SoundExact](../mesh-certificate-v0/SoundExact.lean) separate sound transfer from exact agreement, without axioms in Lean's reports. A candidate can be sound without being located; exact agreement additionally requires it. The new order route uses the dual relation and a located, self-compatible reference in place of the larger original order-law bundle.

Independent combined replay: stock Lean 4.19.0 (6caaee842e94), exit zero, 21 locally staged modules, no sorry or choice in the printed outputs. Source replay order for the downstream chain: TaggedAgreement, MeshNames, RationalMesh, RealNames, RealAdd, RealNegation, RationalSubinterval, RationalFTC, AccumulationBand, RationalSlope, RawSecants, SlopePath, TagReceipts, PairedSlopes (compile PairArithmetic before RationalFTC). These reports attest to their printed declarations, not unprinted definitions or hypotheses.

## Import profiles rather than an all-import file

The [four-profile map](four-profiles.json) and [Lean replay receipt](four-profiles-receipt.txt) apply to the earlier frozen mesh tree at 888fc2ffb97081f8afb53dd52cc2f00076e3f18e. There are four verified import environments for all 180 contexts, with appendix wrappers for the three fragments. Four selected roots are pairwise incompatible in both import orders, so under the frozen names no three-profile cover of those roots works. This does not preclude a future shared namespace. An exact shared preamble (e.g. GaussianCleared or the duplicate mesh bodies) is a candidate for factoring. Conflicting statements such as Matched.sound, or an alias versus a structure for the same apparent concept, must remain separate until a qualified adapter or equivalence is proved. The current patch did not perform a namespace migration.

## Shared integer engine follow-up

PairArithmetic and TaggedSplit together went from 520 to 443 source lines, while also supplying the extra operations needed to clear axiom dependencies for seven public TaggedAgreement theorems. TaggedSplit is 245 lines rather than 370 and no longer imports Init.Omega. It delegates arithmetic/cancellation facts to PairArithmetic, retaining its own order and integral-specific arguments. No checked result was removed. Combined stock Lean 4.19.0 rebuild through the integral/slope chain exited zero. With [ComparePublic.lean](ComparePublic.lean), Lean printed 60 public signatures byte-identically before and after (full output hash 80e7b24a1cd54b805bbd4f131715476dd40c177f3d6858d7b1f5eba2b2fe3004). The original 11 finite-calculus theorems and the 7 TaggedAgreement theorems all print no axioms. This does not remove structural induction, the Int/Nat data types, or analytic narrowing assumptions.

Source hashes: PairArithmetic 76fba59407665c5894fde04e7033f216ca185e1cdbc4e9f8aa0a440f12b19e78; TaggedAgreement 8374eff987c6219abb9df3af4929ef763ac8729e404564d3dfeb1765d3aca5a4; TaggedSplit b45918a7755017eeee233f5c7fe949d3925d51c7fc8726469b84d754d6584d25.
