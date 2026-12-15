# Negative quadratic denominators, stock normalization, and point FTC

Lean 4.19.0 independently replayed all files below with exit 0.

- A negative Bernstein reserve now certifies the *original negative denominator* on any strictly ordered rational window, directly feeding the ordinary quotient FTC for every polynomial numerator. The theorem checks positive row stock, positive margin, reciprocal scale, and bounded sign acceptance. The negative near miss on [-2,3] is certified with one split. No old uniform verifier tree is built in this path.
- Any valid raw row can normalize the sign of its common stock while preserving the exact coefficient list used by the original verifier. This implies identical verification for every tree, not just equality of polynomial evaluations. The normalization lemma is reusable independently of the quadratic classifier.
- Equal interval endpoints encoded by different rational pairs return either an exact zero or an actual verified leaf guard **with** the ordinary quotient FTC. A bracket is impossible; the zero branch makes no FTC claim.
- The nonunit test uses [-2/3,7/6] and separately encoded aliases [-4/6,14/12]. Both pass at depth one and fail unsplit for the positive near miss. The needed control reserve rescales by 16, so raw accepted margins are not representation invariant without accounting for stock. The negative-offset variant has two exact raw roots. A separate repeated-root dyadic probe returns the same normalized root -5/24 under both endpoint encodings after one earlier miss.

Main proofs report at most propext and Quot.sound without Classical.choice or sorryAx. This does not imply every root-free window passes at fixed depth or that arbitrary functions are covered by the FTC result.

- `BernsteinSignedWindow2020.lean` SHA-256 `60f2c48646668515827fddf5bd85b877bc2e7187ae2c4023840786ef3cd13b12`
- `NormalizeStock2020.lean` SHA-256 `bbbbbc7d987b10698cbee39ce56208c2aaf4a8e148f3ca6d092e985d80a171a4`
- `RawPointFTC2020.lean` SHA-256 `5ebf7f7719649527067ca588dcece9b999994feea77ab40d9f29fc94a9287413`
- `NonunitWindowAudit2020.lean` SHA-256 `e676c47fb06588242b9fe39242b5dd488b51737e616a48fe4c384e77834a7320`
