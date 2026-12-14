# Bidirectional calculus for certified rational programs

Given a checked denominator-clearance certificate for a finite rational expression on a positive-width rational domain, **JetFTC.reverse** proves that the ordinary integral of its formal derivative on every rational subinterval exists and has the exact strict endpoint-difference cut. Each arbitrary closed-cell tag splits its cell into two parts; uniform secant control bounds the increment error, and endpoint increments telescope. Tags may be cell endpoints. Neither convergence of the derivative sums nor a completed primitive is assumed.

**JetFTC.completed** transports the exact identity to any strictly ordered represented endpoints in the certified domain. The strict lower and upper tests of the derivative integral agree with the difference of independently represented evaluations of the expression at those endpoints. No canonical rational sampler or global mesh is assumed.

**JetFTC.uniform** obtains a modulus for the derivative graph by comparing both endpoint derivatives to the same secant. For a represented center satisfying the inside-domain condition, **JetFTC.signed** gives a unique derivative ordinate and proves the derivative limit for actual expression difference quotients in either orientation. Only strictly separated endpoints enter the quotient. These are both calculus directions for the certified rational class in this represented-real interface, not an unrestricted FTC for arbitrary real functions.

## Additional checks

- For n represented circle vertices, one sufficiently precise rational unit snapshot each suffices to compute a reference diameter missing all of them. Each snapshot excludes at most one of the n+1 explicit candidate rays. No canonical ray, exact global sign oracle, or arbitrary continuous winding is asserted.
- For a minimum-width fixed suffix panel, erasing the unique shortest positive response produces another valid signature. Every other positive erasure is detected. Repetition removes exactly one positive each time until the sole all-negative signature is reached. Nonempty minimum panels cannot detect every single-bit error; no claim about redundant panels or correction.

## Replay

Ten sources independently replayed on Lean 4.19.0 commit `6caaee842e94`, with `LEAN_PATH=.`. All exited zero. 31 printed probes are axiom-free; the other 25 use only `propext` and `Quot.sound`. No Choice or sorry. `TurnAvoidFan` was renamed to avoid a preexisting unrelated module, and it and its dependent `TurnAvoid` were independently replayed after the rename. [Lean receipt](BIDIRECTIONAL-CALCULUS-LEAN-RECEIPT.txt).

| Module | SHA-256 |
| --- | --- |
| [JetChord.lean](JetChord.lean) | `2b0a63319a164fe673e2f36939ed87afa6c56d605cdb7f5dc2fbc58031d1b770` |
| [JetCells.lean](JetCells.lean) | `a5f31cf440149ae28bcfe662e3813847c14c31de0509d2d56f362d0104783203` |
| [JetReverse.lean](JetReverse.lean) | `5658b9e0196aa2dce660c206aee9d86eca2efac4c79ee894cae6905b02e5c719` |
| [JetCompleted.lean](JetCompleted.lean) | `a23910455bec4a71320e455edb87fe7ea952bd1439fbfb158b8f04764e667533` |
| [JetDensity.lean](JetDensity.lean) | `0e73e2fbdbfe621efd2fe6c535989b7c4255c18bace60b5e6fc0dc123cca8fe4` |
| [JetSigned.lean](JetSigned.lean) | `4ec331d5f062e5351c3c75712d78a324056ca13b817b1cedf50e260a958452b8` |
| [TurnSeparate.lean](TurnSeparate.lean) | `fff432f2be274722ffc75d322a25e27eb01da66ef3988840119c5924996bb02a` |
| [TurnAvoidFan.lean](TurnAvoidFan.lean) | `00483ff24ac7350e6d0f32750499b36a30383400bb951686c9e4bd04c09093bc` |
| [TurnAvoid.lean](TurnAvoid.lean) | `810d99e2ce04167bd3584a6692ea800f5c8c25bc2ac2b2662f2c15242aa3943f` |
| [SuffixPanelTree.lean](SuffixPanelTree.lean) | `a5f8d86f87cced1c72e60ffec3397595ed5e2675a95625399d05251b26c97225` |
