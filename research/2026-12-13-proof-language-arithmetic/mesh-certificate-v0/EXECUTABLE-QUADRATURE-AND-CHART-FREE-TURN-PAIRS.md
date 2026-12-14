# Executable ordinary quadrature and chart-free turn pairs

- **Whole-interval integration.** For every verified rational program on a positive-width rational interval and every positive precision k, `RationalProgram.whole` computes an actual left-grid rational sum inside strict error 1/k of the ordinary integral. The estimate is separated from every sufficiently fine independently tagged ordinary-grid sum by less than 1/(2k), including those made from other dense subgraphs. The grid is constructed at the stage prescribed by the expression's computed modulus, not selected by an existential sampler. Raw unreduced stocks can overrefine the grid; this is not a speed benchmark. The nonunit-interval fixture proves that a selected 15-cell estimate is 13/135, not that the integral itself equals that estimate.
- **Rational turns without chart selection.** `TurnPair` holds two whole-number coordinates, not both zero. The cross-product identity identifies equivalent pairs; equivalently the pairs agree after nonzero common rescalings, or have the same exact Cartesian rational-circle readout. Pair composition and conjugate inverse preserve the relation and never divide by a potentially zero chart coordinate. The norm and determinant give a direct cleared squared-chord test. Every rational circle point given in a common stock is represented, even west. Two quarter-turns give the pair (0,2); four return to the east class. This does not add completed-real coverage to this pair interface or encode winding.
- **Exact observation horizon.** `SuffixHorizon` characterizes when all suffixes through length m, including the empty suffix, suffice to distinguish all canonical states: T_m is at least Q_m−1, or the next reduced modulus is one. Failure yields actual colliding states for all those observations and a later distinguishing suffix. The least positive horizon is attained even after a fixed positive prefix and arbitrary cutoff. It differs from the least semantic construction depth: decimal modulus 16 gives depths (1,2), and modulus 10 gives (1,0). No claim of shortest particular-pair search time.

All eight source hashes matched; Lean 4.19.0 commit `6caaee842e94` independently replayed every module in the order below with `LEAN_PATH=.`. All exited zero; all 67 printed probes were axiom-free. [Replay receipt](QUADRATURE-AND-TURN-PAIRS-LEAN-RECEIPT.txt).

| Module | SHA-256 |
| --- | --- |
| [RationalMeshRate.lean](RationalMeshRate.lean) | `9669c25b6c6da052042388787bec1d60f3fab3f18390a86b82f5a122094f8a89` |
| [RationalQuadrature.lean](RationalQuadrature.lean) | `75649a93f9df7a9938c88993e18972181ebdae77209decaca54e6b57aa7ba26f` |
| [RationalIntegral.lean](RationalIntegral.lean) | `fc7e5c22d887657065730be0c44e7a931b2b0c7e3bbb1df7d337935402215b93` |
| [RationalIntegralChecks.lean](RationalIntegralChecks.lean) | `551ce3ab1d8415f76f7d00d093f5c212b1897fdc7137c75f9df6ad48ce0573e8` |
| [TurnPair.lean](TurnPair.lean) | `9d0c4057fb279763c1431469cc294767830ab5b558b56502b19a480d7e48f147` |
| [TurnChord.lean](TurnChord.lean) | `5fe20f32381cc4c7fcd9e47cbc509deafc07eadc7afda3d7e350829307b86592` |
| [TurnDecode.lean](TurnDecode.lean) | `d6949f66e5218c45e157b0272cb10edd41ae01fe1fe5434a1e8aaf1e8c156989` |
| [SuffixHorizon.lean](SuffixHorizon.lean) | `807155144c09ab57657545e6893841a85724d500c783aae168461990e970fdf7` |
