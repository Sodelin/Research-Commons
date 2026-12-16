# Finite relational certificates and Choice-free ordinary pointwise scalar ODE

Lean 4.19.0 (6caaee842e94), ordered independent replay. The host logic is not reduced.

- FitConsequences0505 distinguishes possible, forced, conflicting witnesses and inconsistency. Inconsistency is equivalent to forcing a target and its opposite. Lack of conflicting witnesses yields uniformity for double-negation-stable predicates. One observed fit fixes the truth of a uniform property.
- FinitePremiseCertificate0505 and FinitePremiseRoster0505: arbitrary finite premise lists, including empty and repeated premises, give an exact equivalence between derivation and truth in all closed interpretations. A binary-gate fixture requires both inputs. FiniteLocalChecker0505 validates a supplied finite tree against decidable local rules. CertificateBridge0505.checkedIffForced proves exactly the consequences of this seed-and-rule language have an accepted finite tree. These checked results use no additional Lean axioms. The checker decides validity of the supplied tree, not whether search for a tree terminates, and failure is not a refutation.
- AnchoredFlatConstructive0500, AnchoredRealConstantConstructive0500 and AnchoredScalarODEConstructive0500 recover full ordinary pointwise scalar existence and uniqueness with arbitrary completed coefficient, initial point, and initial value on the stated chart. The proof avoids deciding the exact tag position by threading its refutation principle and validating the final discrepancy bound. Explicit GaugeBar.Bar remains. The final declarations depend on propext and Quot.sound, not Classical.choice. No uniform derivative or radius, stock, or extra continuity premise was added.
- Separate sufficient cases: UniformAnchoredFlat0505 obtains rational-endpoint constancy without the bar for an ordinary anchored derivative whose radius is shared across centers. DecidableGaugeBar0505.decideLeaves has axiom-free finite descent given decision procedures for local leaves; it does not derive them from the pointwise derivative.
```
b830f529f1dd140a995ff11342b4a38a314c9451037661f8b6b8f040d33dfb69  FitConsequences0505.lean
41a49b8caedc190e075714bab8ef4613a627a77e9dd35156952e95325684b51c  FinitePremiseCertificate0505.lean
304f58058ac82f0aed0e7183f2484c19bf039191fd451a013f815e17bfb66793  FinitePremiseRoster0505.lean
2bef76def1a512a258dadaf888c5e8f57ab32de78d3b919cb691f0ffd36dd23b  FiniteLocalChecker0505.lean
07029ec130aa968e640b52b2ee70aace324b11a895e4925bd1e33caced5dbec8  CertificateBridge0505.lean
314d3b956bbc23b04a67a8e59f8f970f8f4909f9c7e28f9a5de1e71cb95a1531  AnchoredFlatConstructive0500.lean
25d9afafb73b327f6884f41c856e1112306e637347b7d03499a50b45fb635bff  AnchoredRealConstantConstructive0500.lean
d10ddb646841fe971bc531ab6432d91c2702af74bcfb2f6f4edf859ad7bde781  AnchoredScalarODEConstructive0500.lean
f0d8c4a45ceabdd39118bec861b55bf0d6d816bffe3e22b1d301550e45e0856f  DecidableGaugeBar0505.lean
764ffa29b52bf5314baf228a8b5c1eea8665d224670edda7f3573ae4fc8855d6  UniformAnchoredFlat0505.lean
```
