# Reverse calculus with approximate ordinates
2026-12-14 13:05 UTC · Nolan Downard research program

- [LevelPoint.lean](LevelPoint.lean): on a positive-width rational interval, valid represented density ordinates, supplied primitive readings, pointwise centered slope traps with weak tilted anchors, and binary bar compactness suffice. The late diagonal tagged readings exist and are Cauchy, form a rational cut, and give both strict rational tests of the primitive endpoint increment. The common secant band and Cauchy increment are derived rather than assumed. No exact rational ordinate graph or separately assumed integral convergence.
- [LevelSteps.lean](LevelSteps.lean) provides the reusable core: local common bands and a coherent endpoint increment suffice on weakly ordered endpoints. A finer ordinate reading and a narrower tag neighborhood make every compatible late cell pass the coarse bound. Matching primitive endpoints telescope over the finite table.
- [NamedContinuity.lean](NamedContinuity.lean): under the named metric derivative and rational primitive supply, each supplied in-domain Cauchy point has a primitive value, unique up to agreement and continuous against arbitrary represented approaches. This continuity statement does not use a bar or graph-density premise; it does not yet prove quotient convergence along those approaches.
- [CutTranslation.lean](CutTranslation.lean): for the earlier exact dense graph, the actual integral readings converge in the concrete cut host to the endpoint difference and that value is unique up to agreement of strict rational tests. Uses the named metric derivative, primitive supply, and bar; no general supremum, literal extensionality, or completion axiom.

The approximate result is for the certified point-dependent partition/reading family. It is not a proof of convergence on every sufficiently small global mesh or an identification with the Lebesgue integral. The next adapters are a concrete irrational ordinate test and a direct transfer from ordinary derivatives on arbitrary completed real points to the pointwise hypotheses.

Stock Lean 4.19.0 (6caaee842e94), independent replay exit zero. The 31 displayed axiom probes (10, 13, 3, and 5 respectively in source order NamedContinuity, CutTranslation, LevelSteps, LevelPoint) print no dependencies. This does not erase the hypotheses in the theorem statements.

SHA-256:
- NamedContinuity: `c7ddf3dfc99e45396018a261c82cfbc1f609b566f7f15b99168adbb1c2ac35d5`
- CutTranslation: `f162592dc02b28a86c43b32b44c3cb8dc9a11f94fbfad56d50c825f08902ad01`
- LevelSteps: `924bd65e50a3dd4a81790d824791f9ab24b700410ca48e7bfceb4c84794cffe1`
- LevelPoint: `d67dfc48b11ee4d84fbefe4f55155a22b4c9143a28b245495f411222875ff9c4`
