# Materialized Bernstein checks and deep quartic replay

Lean 4.19.0 independently replayed every file below with exit 0.

- The recursive checker now stores each node's finite control list instead of leaving nested control functions unevaluated. Lean proves exact Boolean equality to the reference checker at every degree, fuel, and bound. It also proves sound bounds directly. The old reference remains an exact specification.
- The genuine shifted quartic on [-1/8,1] that previously did not finish in the reference replay now passes. Its original quotient FTC theorem is checked with pure kernel `decide` on the materialized depth-nine half-reserve test; no native computation axiom is used. One measured replay of the source file including typechecking and fixtures took about 2.5 s wall, not a uniform speed guarantee.
- Independent controls and stock calculations support the hard fixture. The full reserve rejects at depth nine and accepts at ten, while half reserve rejects at eight and accepts at nine. The comparison of node counts is from a separate instrumented short-circuit model, not a timing benchmark.
- An eager adjacent-sum triangle now gives both exact split vectors without rerunning the Pascal recursion at each output slot. The slot theorems are checked, but this triangle implementation is not yet the splitter used by the new recursive runner above.

Replay of the acceptance booleans is axiom-free. Main soundness and FTC use propext and/or Quot.sound without sorryAx or Classical.choice. Bounded rejection remains inconclusive; no universal runtime or termination depth claim is made.

- `BernsteinMaterialized2055.lean` SHA-256 `553c8629e31a390573ad1ef91290f55cbc19307d22b8a0c9235f8037d72da029`
- `BernsteinFinitePrefix2055.lean` SHA-256 `c66580074a3158215cb62565c1a978c0ba362d01fb58346b7adde1840448bdec`
- `BernsteinMaterialEquiv2055.lean` SHA-256 `4b25e8d8497f65177ac7cbb4a618d752e9d049b2cafca413b773b4c73d0c5fec`
- `BernsteinTriangle2055.lean` SHA-256 `ab82715cc501a805f5350a789763fbc5cca210e7af205974cc1a3abf729868e2`
- `BernsteinTriangleRight2055.lean` SHA-256 `f61f904f45a2b4e8d3757540edf56c13a28269c2ffe4b343808861c13cc2916b`
- `AffineQuarticPackedFixture2055.lean` SHA-256 `2914a65d016a25ebe401ef7ac765989832dffde3631a79937bc9d9f565ee7ce4`
- `AffineQuarticCertifiedReplay2055.lean` SHA-256 `35dce077d281ba56dddbe5fd452efdb2f85e4644bbb17c19a2f1ae6d6959d6eb`
