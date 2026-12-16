# Common replayable proof fragment

For a fixed judgment interface and chosen translations, the shared consequence relation is the largest one that each receiving proof system can establish. Identity and cut hold componentwise. Lean proves that all source proofs replay in all recipients exactly when each primitive source rule has a receiving-system proof from its translated premises in each recipient. One checked refusal blocks the universal replay promise, not the truth of the source conclusion.

The Type-valued trace records a source rule and its finitely many child traces. Given actual recipient-side proofs for the rule pack, Lean recursively produces the recipient judgments; it does not infer missing rule proofs from agreed results. The output is well-typed Lean evidence, not a wire format or a general executable interchange parser.

Seven declarations report no axioms on Lean 4.19.0. This added incremental root is separate from the already running source-only cold Lake snapshot ending at RuleReplayFlatIntegration0731.
```
b87982f14b25bad812d752a49b4758a5fe310693a4001639bffa450313ccb321  CommonReplay0738.lean
3dcb12cda8b187b0b6ad59d006d7d39a707aca098b7fa2b2d0d6473c6f0b14e3  CommonReplayFlatIntegration0738.lean
```
