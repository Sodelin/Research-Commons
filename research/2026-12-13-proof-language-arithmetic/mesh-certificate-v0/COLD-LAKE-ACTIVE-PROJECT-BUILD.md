# Cold Lake build of the active project

**PASS**. Lean 4.19.0 (6caaee842e94), Lake 5.0.0-6caaee8. Fresh isolated package assembled the 1,633 local Lean sources reachable from RuleReplayFlatIntegration0731, enumerated as the library roots. Initial project .olean/.ilean/.trace/.hash count was zero. Existing compiled project objects were not copied; LEAN_PATH and LEAN_SRC_PATH were unset. The toolchain's bundled libraries were not rebuilt. Command: `lake --no-cache --no-ansi build Foundations`.

The executor interrupted the single cold run at 1,400 fresh local objects. The unchanged source snapshot and Lake configuration were hash-verified before resuming the identical command; only objects generated during that initially empty workspace run were reused. Completion exit 0 includes exactly 1,633 expected local .olean paths with none missing or extra and successful root build. No "declaration uses sorry" warnings appeared in either build phase. This is not an uninterrupted run, a claim that all declarations are axiom-free, a byte-for-byte audit of all public archive sources, or an archive-wide rebuild. Subsequent CommonReplay0738 is outside the pinned snapshot.

Separately `lake --no-cache env lean ColdBuildConsumer0747.lean` passed against the cold artifacts. It consumes both closed proofs, their open refusal boundary, binary transport and the rule-replay theorem. The first consumer draft used unresolved placeholders in statement headers, which were replaced by fully written terms; no project proof or source changed. This was not a configured `lake test` run.

| Receipt | SHA-256 |
|---|---|
| Lake configuration | 137fb0414392b14f2b9a73ebddb223a8afc75b8790dfede3b4f68147c9d8b190 |
| Frozen source manifest, validated before and after | 55e3b634b0689bc94e53adc8275e8b449ebc3d1864bfbca853083c3ddb0b95d7 |
| First build log | b63eb5724425c0c6cc300da01f4fe4c861f6222ba633e7d66c3a8906187a9370 |
| Resume build log | 2637ca3bae31e37a00095f1fbc854c8ee70500313c03b0ef958fc443f7dce988 |
| Corrected cold consumer log | 67ddb53cb1dc64b51e8d2defca653132f7c0562d8833ca4a766a6da0f78a37cc |
| Resulting root object | 93e9817f849872591675db9fca4ae894d39c5b8cf29fd1ed205c4236b7ff00f4 |
```
65867975e4a409e7b84b994b7b5b3bbe178daae7d9a9b2846a6100c0b1906d2c  ColdBuildConsumer0747.lean
```
