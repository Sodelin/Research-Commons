# Uniform rational rates, guarded turn refinement, and exact panel decoding

- **From exact remainder to uniform rate.** The verified rational-program denominator guard and computed expression envelope M imply that for any two distinct rational inputs in the certified interval, a displacement smaller than 1/(4kM³) makes the quotient differ from the formal derivative at the first input by strictly less than 1/k. The derivative uses the original first input, not a shared chosen encoding; arbitrary rational recoding gives the same derivative. No assumed sampler. No completed-real derivative theorem or full reverse FTC yet.
- **Guarded turn refinement.** For a chosen reference diameter and witnessed strict sides for vertices, replacing a short positive represented arc by any strictly increasing subdivision in a common signed hemisphere preserves seam counts. The two subdivisions may use different charts and independent names for equivalent vertices. A triangle whose two forward pieces meet a strictly negatively oriented short direct edge has defect exactly one. A rational three-edge positive cycle is checked. This does not assert arbitrary continuous-path winding or remove the strict branch guards.
- **Decode the minimum panel.** For a fixed minimum-width separating suffix panel, the unique shortest positive test, or the unique all-negative case, recovers the represented machine state. An executable validator accepts exactly genuine response signatures. This is not error correction against a change into another genuine signature or an adaptive-query bound.

Independent replay with Lean 4.19.0 commit `6caaee842e94`, `LEAN_PATH=.`, exited zero for every file listed below. All 41 orientation/decoder probes were axiom-free. The 18 derivative probes use `propext`, 17 also `Quot.sound`; none use `Classical.choice` or `sorryAx`. [Replay receipt](RATES-REFINEMENT-AND-DECODER-LEAN-RECEIPT.txt).

| Module | SHA-256 |
| --- | --- |
| [JetEnvelope.lean](JetEnvelope.lean) | `d0c2aa5b7a3e50621bc3a053a932814cbee1fdd27848f8fad705e7c927e74d9a` |
| [JetMass.lean](JetMass.lean) | `64f2edc999121216ee4b28051dc09b7f5228f36443ad452146e3d9214a3303d8` |
| [JetRate.lean](JetRate.lean) | `854bdc1a267a2d3a29d493ae131fa2fd6679d008d0cc134cb0c8ba0a3ac0ac8b` |
| [JetScale.lean](JetScale.lean) | `a320755ffba15d9666bcf5f8a1acd941174f4c429aa57169226fdf8b40a8c57a` |
| [JetAnalytic.lean](JetAnalytic.lean) | `897cc98b3c103693161845924c63d283b07b6aed50eeaa9fe56bc8b33e054943` |
| [TurnFlux.lean](TurnFlux.lean) | `b04d687c62b13dbbac1c201d19b5b6866d599f477ee25128a7624017d8a185bc` |
| [TurnRefine.lean](TurnRefine.lean) | `67973eea7d82421746af3ba8f9bb532f7f42a473d7d110a558a795b9e67c4c54` |
| [TurnTriangle.lean](TurnTriangle.lean) | `834f917ca39fcbc0b7f3c099c10a4fea65d88765e01d39c864cf6ec3dc3fb229` |
| [SuffixPanelRead.lean](SuffixPanelRead.lean) | `22e262c373dd5ae25824d53456892ec18c65c2f0c1ba89b490cc60c2e138c9ac` |
