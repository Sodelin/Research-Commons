# Sampler-free integral readouts: dependency reduction

Stock Lean 4.19.0 (commit 6caaee842e94). A clean 16-module dependency replay and a separate replay of the cut descendants succeeded. The audit below has 17 no-axiom reports; some of those were already clear before this pass. In particular `ArbitraryTag.both`, `UnitCauchy.uniform`, `IntegralReadouts.cauchy` and `IntegralReadouts.located` are now clear of both `propext` and `Quot.sound` without changing their statements.

This covers all admitted tables, not just a selected sequence. It still uses the stated relational supply, fraction representation rules, Lipschitz bound, finite grid structure and finite induction. The full two-sided cut and strict bracket results still report axioms. Adjacent-interval addition and the full real FTC are not claimed here.

Replay [ReadoutDependencyAudit.lean](ReadoutDependencyAudit.lean) after building the imports. The selected declarations report:

```
'ArbitraryTag.affine' does not depend on any axioms
'ArbitraryTag.one_sided' does not depend on any axioms
'ArbitraryTag.both' does not depend on any axioms
'UnitCauchy.uniform' does not depend on any axioms
'RelationalTail.lower_cutoff' does not depend on any axioms
'RelationalTail.split' does not depend on any axioms
'RelationalTail.pos' does not depend on any axioms
'RelationalTail.disjoint' does not depend on any axioms
'RelationalTail.located' does not depend on any axioms
'RelationalTail.lower_transfer' does not depend on any axioms
'RelationalTail.halve' does not depend on any axioms
'RelationalTail.compare_iff' does not depend on any axioms
'RelationalTail.same_iff' does not depend on any axioms
'IntegralReadouts.cofinal' does not depend on any axioms
'IntegralReadouts.cauchy' does not depend on any axioms
'IntegralReadouts.located' does not depend on any axioms
'IntegralReadouts.disjoint' does not depend on any axioms
```
