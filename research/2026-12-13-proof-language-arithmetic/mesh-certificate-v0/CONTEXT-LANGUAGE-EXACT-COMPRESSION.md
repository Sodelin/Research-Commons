# Exact compression under every continuation

**Proved in Lean 4.19.0.** For a deterministic state transition and a chosen observable, equivalence by every finite continuation is the largest transition-stable relation preserving the observable. In particular a representation commuting with each transition and preserving immediate observations cannot merge states separated by any finite word. Such a word is a checkable countercertificate to exactness of the proposed representation.

## Scope and audit

- The comparison quantifies over every finite word, including the empty word. Neither the state nor the action type is assumed finite; this is not a terminating decision procedure.
- Inputs are specified state/action types, deterministic transition, and observable. It does not recover causal mechanisms or Lean client elaboration unless those aspects are included in the model.
- Lean `#print axioms` reported no axioms on all five named declarations. No `sorry`. The aggregate imported the previous verified root and the new module incrementally; no full archive cold-build claim.
- Replay: compile `ExactContextLanguage0700.lean`, then `ExactContextFlatIntegration0700.lean` with the verified Lean 4.19.0 toolchain and existing import path.
```
c225583a3d543fad5afc6a5660cacf5185e70084862042359b9b2f06b6760022  ExactContextLanguage0700.lean
75a6130d676ca96d9caa77eaca11e882280fe569273167da016cd17a8d91627d  ExactContextFlatIntegration0700.lean
```
