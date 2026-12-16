# Refutation certificates and bar-free anchored flow

Lean 4.19.0 (6caaee842e94), checked by replay. Scopes:
- FitRefutation0510: no fitting counterexample is exactly double-negated truth on every fitting state; exact positive truth follows for stable conclusions, including when refutations are glued across a covering family. CutFit0510 applies this to exact agreement of two cut readouts without deciding order. Semantic agreement uses no axioms; equality of Lean structures uses propext and Quot.sound.
- FiniteCheckerDiagnostics0510 directs rejection to an actual subtree with a failed local rule; ordered siblings matter. FiniteCounterexample0510 produces a fitting counterexample from a finite supplied search roster, and no hit yields global forcing only if the roster covers every fitting candidate. No fit is mathematically different from success in a consistent example. No additional axioms in these diagnostics.
- UniformAnchoredRealConstant0505, UniformAnchoredProduct0510, UniformAnchoredScalar0510: the ordinary one-moving-endpoint derivative with one shared radius per precision gives a bar-free flow for any completed K and arbitrary chart anchor/initial value. It uses neither a supplied value bound nor separate continuity. The resulting exact trajectory recovers the stronger two-moving-endpoint derivative for this ODE. Chart endpoints need not be apart; propext and Quot.sound remain, no Classical.choice.
- FiniteAnchoredGauge0510: a second constructive input accepts finite rational cuts with actual completed tags and local one-endpoint checks at those chosen tags, with each cell's own resolution. Such exhibits at each precision on rational prefixes, plus point-local anchored derivative for the continuity step, imply constancy on the completed chart; no global uniform radius, generic bar, or Choice required. Shared-radius hypotheses supply those exhibits, but unrestricted pointwise existence has not been shown to supply them.

```
92de188d1806c72fb05e925289b431faa9f2461ef8ea3051db527a9d7a872029  FitRefutation0510.lean
6c269d46c141b9bcc68dab45ac46597a099e4552ba713fb16fed40c87774fc47  CutFit0510.lean
784c490a37c046e948502473683f525fc80274159ae0caf29e12eeb26cf6f438  FiniteCheckerDiagnostics0510.lean
735021c1aaafd6afdcf7198bcb653194db7ede3ead86b033d5033fd8365205b8  FiniteCounterexample0510.lean
703b1e53601bbae713d82a6cc7be243a747265786b11d1ced0e531dcba30ab45  UniformAnchoredRealConstant0505.lean
15d81e023dc230124bf2d80fc8249cac875d773fa9e7fbbce20f81679668287d  UniformAnchoredProduct0510.lean
e9f4cc8886a1e7325ece1fca200fb26d7438441d62ce97b8aecdfa0dd9a17a35  UniformAnchoredScalar0510.lean
b3a2d6076c635d4235c1806941022834a241ad713b873ed0fbd0a0aa065d6a2b  FiniteAnchoredGauge0510.lean
```
