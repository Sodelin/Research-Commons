# Contextual consequence, finite covers, and local-to-global observation

Lean 4.19.0 (6caaee842e94), ordered replay. The host logic and stated data are retained.

- ContextualMarks0528: from a total binary operation and Prop-valued tests, compare objects by preservation of each passed test in each constructed one-hole context. Transitivity, context composition and greatest compatible test-preserving comparison check without additional axioms. The right residual exists exactly when the admissible inputs have a greatest member; it is not automatically supplied. The Boolean fixture shows this directed comparison can go beyond equality.
- ContextualReduction0530: mutual contextual comparison is the coarsest exact test-faithful congruence. The unique relational factor uses Quot.sound, but no Choice; selecting a function from an arbitrary propositional surjection uses Classical.choice as stated in its receipt. Two-sided weakening plus contraction is equivalent to the operation being meet in the comparison, implying exchange; the relational statements do not require extra Lean axioms.
- ContextBasis0530: if all contextual tests are positively definable in selected tests, and each selected test is an original context observation, comparison using only the selected tests is exact. Negation is not a positive connective here. Giving all observed tests negative duals makes the directed preorder symmetric when each test is doubly-negation-stable; not necessarily literal equality. No additional axioms in the printed claims.
- ObservationPatchGluing0530: explicit coverage and local overlap agreement give a unique pointwise global dependent report. A supplied finite roster with decidable membership yields an executable cover. Overlap agreement does not force global admissibility: independently realizable singleton reports can glue to a forbidden pair. An additional local-to-global admissibility law is explicitly isolated. Literal function equality uses Quot.sound; pointwise statements and obstruction are axiom-free.
- CostedCuts0515: closed target-excluding candidates force any feasible finite selection to hit their exclusion cuts; disjoint weighted cuts give lower bounds. A hub example has a matching explicit optimum. No claim of an algorithm for arbitrary least premise sets.
- Integration umbrellas check that these interfaces import together in the existing verified local environment. This is not a report that all archived snapshots or all published repository paths compile from scratch as a single project. A clean 15-module subpackage and the larger ongoing replay are accounted for separately.

```
f206d13c2d858ddef095734e426279f1b5ae2d66644920260e745fb63d42f27c  CostedCuts0515.lean
b7c05da9daf4fdc723dfcba6b0bd2a596288a0676c987075b74d9c1b8f28ec5e  DeductiveReadoutIntegration0521.lean
199b3465caf5a91d7e217f3d605e45c5edc4faff322b330028b1b7fe457eb2cc  ContextualMarks0528.lean
0951ff4cce27e53c105618a0801d39cb3a73c2a8988d3ed8488ff915192e6696  ContextualReduction0530.lean
38f71ef4c290ab0ffc76de0ebecc8df500fb04d9e8984a5d9c1f8097d88c6ca2  ContextBasis0530.lean
d2b55e39d0cadd75f86ee18e0810b805d2e0214844a0510a90fc41072c5cc1ff  ObservationPatchGluing0530.lean
bbd8e583be99ca89c6accd03597e1f6278cfb4c6e106ecf4006c4eafe76459c4  ContextualReadoutIntegration0530.lean
```
