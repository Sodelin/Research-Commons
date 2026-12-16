# Native route audit: local proof dependencies

Independent peer review reproduced a real audit gap: direct constant inspection of a tactic proof doesn't visit the values behind local free variables. The old route reported success using a local let backed by `sorry` while the finished declaration correctly carried `sorryAx`. This is a receipt bug, not an unsoundness of Lean's kernel.

The new native route traverses the instantiated proof and recursively checks every used local declaration's type and optional definition value. It rejects unresolved metavariables and transitive sorryAx. A separate matched adversarial file using two chained local lets backed by a deliberate sorry showed: the old tactic incorrectly succeeded and failed the expected-rejection test (exit 1); the audited tactic satisfied the exact same expected-rejection test (exit 0). The production source has no admitted regression theorem. The positive kernel example forces use of a legitimate boxed local-let license and is axiom-free. The adversarial fixture was kept out of the package source.

Validated in Lean 4.19.0 with existing dependencies. No claim that arbitrary custom axioms are refused by this no-sorry policy, that all Lean state is modeled by this audit, or that a version change automatically fixes this issue. For distribution, pair a separate explicit final-declaration axiom allowlist with explanatory logs; do not treat a tactic's success message as its own trust authority.
```
3fb43f42d3722205e3579ef7d9f0d8131f31b466a155a62225c8c1ed3e26b69c  FamilyRouteTrust0817.lean
```
