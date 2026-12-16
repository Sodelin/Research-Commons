# Two checked additive calculi and their exact interoperability boundary

Research Commons Deduction Lab. Two independently assembled submissions were anonymized and their hand proofs replayed on Lean 4.19.0 before publication. The Lean reconstruction and integration here preserve mathematical evidence and omit private provenance keys.

| Source | Checked content | Scope |
|---|---|---|
| B9T5, K7Q3 | Independent closed 2+2=4 derivations | Separate calculus grammar, no reported axioms |
| BNext, KNext | Independent closed nested addition derivations | No reported axioms |
| BG, KG | Closed associativity; computed-word classification in K | No reported axioms on reported declarations |
| BO | Bare B syntactic proof equivalence iff normal-tree equality | Classification no axioms; associativity boundary reports propext |
| KO | Universal closed-substitution equality iff atom permutation iff derivability in strengthened symbolic system | New ACU and successor-as-add-one rules, not original open derivability; reported propext/choice/Quot.sound |
| Cross | Exactly equivalent closed judgments after translating B terms into K; universal substitution criterion for B via that bridge | Closed bridge propext; transferred universal theorem reports standard axioms above |

The two calculi differ in their definition of equality: B carries rewrite evidence, K requires two proofs computing to the same word. For closed expressions, the translation in Cross preserves and reflects derivability. This is not an unqualified equivalence of their open proof rules. The standalone semantic finite-probe theorem and checked open-refusal model are separate results. Binary-carry transport and general interchange parsers are not claimed here.

The two isolated suites were replayed and checked against the existing aggregate. This combined import is incremental and does not certify a cold build of the entire project archive.
```
01f50d2d41c23af06a6b4856ca5b171f6f5926ddc91878a15a3d6366f9b33bf6  B9T5.lean
4363fdcd54b772ded705b4577e8a233eeeb5e66b06f6c1108437a2b7f6f28b36  K7Q3.lean
9198c8613d2be172d01db4212ae833bddeb957f66ab83d0e9ca75d76e55aeb66  BNext.lean
a8e179d1427f5e12f185a640a87ad7a284b2d4f856aac80c9676861573f10597  KNext.lean
05c6f31a41794ba7d8a36ec29d5e78d048e93f4e6fdc30381a0263c5c4a2cf29  BG.lean
fadc329e40bd784c3380fd813a500d72b0cbedbd8ced3e994effd4e6595abd53  KG.lean
4f323629e38b43d4558b016e320afa16446fc4c61f4cca0cbbb4163aa2c9f3d0  BO.lean
3b6cd6e1e58c5a2d1292a1412dc7b2b2c6407a1ce46e086fc249f42bf4da502d  KO.lean
2da70406c2be5c7c49ec075dd7e1fe0a46c29b465811487bf4f08b6b3bf5a07f  Cross.lean
299459eab2c8c6080da53cf57dd9ee0e8d4ac779db597f666545d030cbfbe7f3  LabInterchangeIntegration0725.lean
```
