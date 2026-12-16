# Reduce proof assumptions and test real clients

The exact same uniqueness statement for three pair-count tests now uses no axioms. The earlier checked proof via the executable inverse reported propext and Quot.sound. The alternative proof equates doubled counts by addition reassociation, cancels a common summand by induction, and uses natural-number multiplication cancellation. This removes dependencies for identification; it does not change the dependency report for the separately retained division-based decoding theorem.

A small verified regression shows why retaining only equations is insufficient for context-sensitive reuse. Implementations n+0 and 0+n both return n; the original client works by definitional reflexivity with symbolic n, but the replacement fails that same proof and requires the zero-addition lemma. The failed tactic is intentionally tested without leaving an unresolved declaration. The combined audit is stronger than preserving a list of theorem names.

All checked declarations report no axioms; all three sources compile in Lean 4.19.0 (6caaee842e94) exit 0. The shared flattened closure is 1,591 modules when including these newly added claims, not directly comparable to the unchanged-scope 1,584 count. Canonical downstream affected replay is separate and remains in progress. No whole-repository deletion or assumption-free Lean foundation is claimed.
```
44d723f1ad15718a7ffbc87b3ef592ad23278c58920d18e2268820d2d165f87c  CountMenuNoAxioms0617.lean
6de56235e1dd16bf584d366053e2d758a1538624ead3062e36d580da9e3e74f1  JudgmentalClient0618.lean
35f51f63268e8c5012858f78853b68621f5be52df8277a5fe194ad60f5d67bf8  CompressionBehaviorFlatIntegration0618.lean
```
