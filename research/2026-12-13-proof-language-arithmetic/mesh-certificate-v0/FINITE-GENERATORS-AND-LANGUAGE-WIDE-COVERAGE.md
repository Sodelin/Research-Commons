# When finite seeds cover a whole generated language

For an explicitly given finitary signature and seed family, a predicate true on the seeds and closed under each constructor holds throughout the generated fragment. Thus for two maps into the same target interpretation, if both preserve the operations and the target respects pointwise equal arguments, agreement on a given finite seed family is equivalent to agreement on every generated term. This is a structural theorem about generators; separating interpretations are a different finite-test mechanism, not established in general by this theorem.

Coverage, preservation, and congruence are explicit inputs. Agreement on a finite basis need not be cheaply searchable or portable to a larger signature. An exact failure fixture: x^2 and x agree at 0 and 1 and differ at 2. Lean 4.19.0 reported no axioms on four declarations. The aggregate check is incremental, not archive-wide.
```
8cf6a91f0649677a282ca774e72c81e67f2bef4170e71533f6780b227969fe0e  GeneratorCoverage0726.lean
d481c69bb72424ee13f1f3ecab48409b365a713e722c84dd32837767b58c8c61  GeneratorCoverageFlatIntegration0726.lean
```
