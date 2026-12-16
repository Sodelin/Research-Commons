# Equivalent foundations and exact closure transport

Lean 4.19.0 (6caaee842e94), replayed modules in order.

- ProfileEquivalence0550: two families of admissible reports induce exactly the same directed consequences iff each original profile of each family is fixed under the other's consequences, equivalently their arbitrary-intersection completions agree. Includes an example of different Boolean-profile families with the same deductions. Pointwise equivalence avoids function extensionality; the printed declarations have no additional Lean axioms.
- FiniteBasisClosure0551: an arbitrary extensive monotone idempotent closure agrees exactly with the calculus of all its valid finite-premise rules if and only if every consequence has finite support among its premises. Finite support of actual derivation trees is shown constructively by collecting premise lists; no Choice or additional axioms. This separates unrestricted observational consequence from derivability by certificates with finitely many inputs. Neither deciding rule validity nor algorithmically finding supports is assumed.
- ClosureTransport0550: under an adjoint comparison, a local closure induces a pulled-back closure with exact conditional rule transport. This does not guarantee literal commutation of projecting the result and running the local closure; recombination is the exact extra criterion. For two closure operators, preserving each other's closed inputs is what yields both directions of commutation up to preorder equivalence. Two-bit example shows rule transport without literal commutation.
- Integration: eight more sources were byte-verified at public pin 8f55caf4b750130eeb986debc03acfcdadae92ad and compiled with PublishedMeshDeltaProbe0550 against the 1,574-module foundational base, for a 1,583-module closure (source list digest 2d20fc0bbb9fb72c7504312202bb7809b81096593956674647fa80524fbe7e9f; exit receipt a67a1e73d97bc9c410bd285c655a795cb9df85a603a0cb7449eb71fbdec390ee). FoundationConsequence0552 compiled those roots with three newly checked modules in an isolated incremental build, giving 1,587 selected modules; root log 0e155b58ba5b0f3ed7472f9ac4ac0574dc202557b522992a0b4fb1d0bcb282c2. Not a claim of repository-wide closure.

```
9b5af31852da9d2f18461a21eee420aaa612cd14c535ae5feb194caae997618d  ProfileEquivalence0550.lean
e04e4596b0673f0164c1dfe3c7d086d16ec0c0fe715d513c914816f65640b9bd  ClosureTransport0550.lean
98654e5780a2b1beb170796f241fdabe32f3139a4428621f821fd24e8c3037c9  FiniteBasisClosure0551.lean
a109ecdee2c8979afa811234521e35460dde248ba7763f7cadd699d8e09bc68e  PublishedMeshDeltaProbe0550.lean
efe76698830b7983fd950e4eef6911d24effd40475f11ca9d3b8c0259a491ec6  FoundationConsequence0552.lean
```
