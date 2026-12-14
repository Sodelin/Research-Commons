# Six direct-term and proof-dependency checks

Each standalone file was replayed under stock Lean 4.19. Use `lake env lean tactic-free-six-pass/File.lean` within the binary package. `BinaryFamily/TacticLesson.lean` is the exact introductory example; `audit/TacticTermAudit.lean` compares its transitive proof dependencies.

- Consecutive budget: same exact five-versus-four mechanism written as constructor terms. The zero-axiom budget theorem replaces the imported list lemmas that used propext; natural-number order, recursive proof objects and equality transport still remain.
- Backward trace: the outer tactic proof and an explicit recursor both use the same proof spine. Redoing helper proofs removes named axioms from the stable-completeness core. The finite deadline still uses propext and Quot.sound. Explicit kernel recursor and executable structural evaluator agree pointwise, but the existing Lean compiler does not compile that raw dependent recursor to data.
- Passing Church terms: trace reading, uniqueness, cut/fuse inverses, natural transport and held-witness reuse are reproved as terms. Executable functions remain unchanged. Legacy imported support is kept with the exact combined source; the newly scoped proofs avoid tactic blocks.
- Guarded context: decisions can distinguish abort reasons as well as successes. Explicit dependent matching gives the same observation rule under closed continuations without tactics or named axioms.
- Divisor transport: explicit maps compute exact divisibility witnesses in both directions and round-trip. The checked proof has no tactic block, but imports previously proved Nat arithmetic lemmas; source style does not remove library dependencies.
- Dependency control: on exactly the same Int-to-Nat inequality, both default simp and omega used Classical.choice and Quot.sound, whereas an explicit term and simp only with an audited lemma used only propext. Using a tactic does not intrinsically change foundations.

The small Boolean example distinguishes removing a proof-writing command from removing what it imported: both proof terms still eliminate Bool and assert Eq, but the explicit version avoids Eq.rec. A separate same-statement clock fixture removes explicit equality transport entirely via direct constructor equations. Definitional reduction and kernel recursors still do work; proof-only terms normally erase at runtime.
