# Lean-native family routing

This experimental route selector is built from Lean's existing custom tactic and declaration-attribute facilities. `@[family_bridge]` registers a checked iff declaration (registration refuses sorryAx in its dependency closure). `family_route` gathers registered candidates locally and through imports, tries at most 32 in deterministic name order, and asks Lean's existing proof search to close remaining premises. Failed attempts restore tactic state. A failed search is not a proof of nonderivability.

The initial tactic handles the demonstrated binary-interface bridge shape (two explicitly supplied inputs). It does not infer which declarations form a family, automatically produce a transport proof, or make arbitrary cross-language proof certificates portable. No external runtime or tool is required beyond the existing Lean environment.

Lean 4.19.0 tests: two differently scoped bridge declarations registered; tactic automatically picked the binary bridge for associativity and the evaluation bridge from a separate importing module; it could not use a closed bridge to settle the unsupported open claim. The actual proof of nonderivability was supplied separately. The two positive theorem audits report ordinary dependencies as shown in source; the negative audit reports none. No sorryAx accepted. Four file checks including the importing consumer are incremental. This does not modify or enlarge the earlier 1,633-source cold Lake receipt.
```
7e83facbf2b4505934e682a67a14f6d4858443496a6f000355a49bbd9b37ebec  FamilyVia0804.lean
75d26d5a9ae14f00d879ae61d1b9ffd4949f932add8e5685fafe13b5d3d195d0  FamilyRegistry0805.lean
c6b331f99cdee461aa7af707ca9be966012ea5be907c8120bcac4a40e33d05d2  FamilyRegistryExamples0805.lean
9793ba752be3d3ef3cbab959447be48bd8394d89ad9ea8c35bc0a27280747ce9  FamilyRegistryImport0805.lean
```
