# Recovering counts without singleton tests

The joint-count theorem previously used singleton selectors as a sufficient test menu. They are not necessary. For arbitrary natural numbers a, b, c, the three pair sums a+b, b+c, a+c determine all three by an explicit executable inverse using subtraction and exact division by two on consistent readings. No direct single-coordinate access is assumed. If one of the three tests is dropped, the remaining two need not determine the signature: (0,1,0) and (1,0,1) match on the first two pair sums and differ on the third. This is a precise finite case of the more general restricted-context linear identification question, not a claim that all coarser test menus suffice.

Verified Lean 4.19.0 (6caaee842e94), exit 0, standalone and flat shared import umbrella. The recovery and identification proofs report propext and Quot.sound; the two-record collision is axiom-free. No sorry or Classical.choice. The 1,588-module flat closure is cache-backed, not a cold canonical build.
```
5a613fbe59425054834d8896cbcbfb5950c98b90521ccba8a522669ee67cc515  CountMenuIdentifies0615.lean
e85103ab6732988cf727e0a45f353c7011aa7c4f304bbac4b54d5df186e5fb4e  CountMenuFlatIntegration0615.lean
```
