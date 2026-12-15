# Raw multiplicity basis and packet-width FTC

**2026-12-15 14:40 UTC.** Independent Lean 4.19.0 replay exited 0; all 26 named axiom probes are clean.

- [Executable multiplicity basis](MasonRawMultiplicityBasis1440.lean): from a raw integer coefficient row, the already-computed derivative-gcd trace now yields a list of squarefree, pairwise-coprime rows, ordered by multiplicity. Their indexed power product recovers the source up to explicit nonzero integer scalars, coefficient by coefficient. It does not require a factor roster, split irreducibles, or normalize the stocks. As a smoke test, the input `[1,-1,-1,1]` returns two rows proportional to `1+X` and `1-X`, with exponents one and two.
- [Single stocked difference](MasonRawNestedDifference1440.lean), [degree measure](MasonDifferenceMeasure1440.lean), [all-pair Bézout](MasonNestedPairwise1440.lean), [weighted telescoping](MasonWeightedLayers1440.lean), and [actual trace connection](MasonActualLayers1440.lean) separate the constructive obligations. A constant in a multiplicity slot records no positive-degree factor at that multiplicity.
- [Packet-width FTC](PacketWidthFTC.lean): an admitted bivariate divided-difference modulus gives the width-based remainder criterion on actual tags. A dense subgraph of accepted diagonal derivative ordinates still yields the represented FTC identity on guarded rational packets of arbitrary coefficient-list degree. This retains the packet guard, modulus, and representation hypotheses; it is not an unrestricted real FTC.

```text
5617f7e01bfe8bd71cc1b42935fb47fd7e3d11d0eb34cd49f0177679764a03fd  MasonRawNestedDifference1440.lean
d5c8514a828c13c567857047a4c1991d854bea1f4711ff6dcbb45515efc9ea56  MasonDifferenceMeasure1440.lean
e38b78cec1d387c2e0840f0a5fcd97edacdc55237935a2dbd0578eb956d842ad  MasonNestedPairwise1440.lean
f19e267cae02229dbd5f3d519d032dc70910fbf6035d3b9dfa065f0e0bedfa78  MasonWeightedLayers1440.lean
e5e9881361ab936eba8b30e25d3df43f4146a1f139b581c70247fc42f0440fc6  MasonActualLayers1440.lean
2c5c84259decf4c6f1eb1cc361833f5cee807f7af9aebe24890e4c65ca0fb943  MasonRawMultiplicityBasis1440.lean
500d1eb761add7f742e6d8ce1fd38953e3110c8022bf90f8c93ef367e19edbcd  PacketWidthFTC.lean
```
