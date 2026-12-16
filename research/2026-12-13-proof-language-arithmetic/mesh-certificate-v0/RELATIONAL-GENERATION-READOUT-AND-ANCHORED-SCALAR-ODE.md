# Relational generation, reconstruction, and the ordinary pointwise scalar ODE

Lean 4.19.0 (6caaee842e94), independently replayed in the order below. These are separate scopes, not a derivation of the host logic.

- **Read and reconstruct:** `JoinObservations0500.readRebuild` shows, for arbitrary dependent view types and relational reports, that all reports of a candidate are admitted exactly when every member fits the rebuild. The join has exactly the original views and is the largest candidate with them. Exact reconstruction requires ruling out every additional whole admitted by those views. `ParityViews0500` checks that the disjoint parity classes on three switches have identical pair views, and that their join includes every triple. The printed declarations require no additional Lean axioms.
- **Generate and induct:** `RelationalGeneration0500` constructs the least seed-containing predicate closed under a given relation. Domain-wide induction is equivalent to finite-path coverage, not automatic even for a total deterministic relation. Equality is recovered from observational indiscernibility exactly when the observations separate points. The printed declarations require no additional Lean axioms; existing Lean logic and inductive definitions are still used.
- **Ordinary pointwise ODE:** `AnchoredScalarODE0500.flow` and `.existsUniqueOn` cover arbitrary completed K, anchors and values on a nondegenerate bounded chart for the ordinary one-moving-endpoint derivative F′=K·F. The exact formula is F(Y)=exp(K(Y−X))F(X). No uniform derivative, supplied value bound or extra continuity premise. The bisection bar remains explicit and the existing constancy component uses Classical.choice for tag position; see each printed axiom receipt.
- **Reduced tag split:** `AnchoredStableBracket0500.bracketTest` eliminates Classical.choice for any stable consumer of the bracket certificate, at the same derivative hypotheses. It still uses propext and Quot.sound; it does not return the existential certificate outright. Threading negative bracket information through the finite mesh and taking it back to equality is the remaining integration step.

```
5f9830070bc1f50405177f3440a37a57d8609c0a006df5df3fd58b0a65b9633b  JoinObservations0500.lean
cde327b0dae5d697bf2ea8bcdcbc59a655b87b770ae96496e1317e6a64be4f39  RelationalGeneration0500.lean
d43d6501610c9690f98ba5abe5c829ce79ec5e31a11cad6b4454bba971c3cfa0  AnchoredStableBracket0500.lean
4b12125532aec155ef0ef30ce85ddf04398c785d49e31bbed5f448b208448c59  AnchoredScalarODE0500.lean
```
