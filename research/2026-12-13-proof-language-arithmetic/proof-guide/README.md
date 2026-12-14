# Derivation-language proof guide

## What was audited

Pinned source: [888fc2ffb970](https://github.com/Sodelin/Research-Commons/tree/888fc2ffb97081f8afb53dd52cc2f00076e3f18e/research/2026-12-13-proof-language-arithmetic). This covers the entire published derivation-language subtree at that pin, not all of Research Commons, private repositories, unsynced work, or separately scoped RH research. All 305 Lean files were inventoried and cloned as exact Git blob content. Native stock Lean 4.19.0 checked all 302 standalone files with their resolved imports; three appendix fragments were indexed but not treated as standalone modules. This is not a claim that all independently authored namespaces can be imported together in one package.

The replay saw 2,415 printed axiom reports, including prints for imported declarations and repetitions: 1,400 empty, 788 with both propext and Quot.sound, 180 with propext only, 46 also containing Classical.choice, one with Quot.sound only. No compiled log warned of a declaration using sorry or printed sorryAx. These are **report counts**, not a complete axiom census per theorem. The source-search index contains 6,795 declaration-name candidates, including repeated short names and private declarations; it is navigational, not a canonical unique theorem count. No assertion is made about unprinted proof terms from those counts alone.

## Find a theorem by what it does

| Question | Start here | What it does not imply |
|---|---|---|
| When do two action bodies behave the same? | [FreeProofAction](../FreeProofAction.lean), `observe_iff_equal` | Every coherent family of finite observations comes from a finite body. |
| Do unary and binary readings preserve the actions? | [Transport](../binary-core-v0/BinaryFamily/Transport.lean), `unary_roundtrip`, `binary_roundtrip`, `preserves_splice`, `replay_body` | Free finite construction or the semantic bridge was eliminated. |
| Can distinct exact grids name the same result? | [MergeReadout](../mesh-certificate-v0/MergeReadout.lean), [BandNames](../mesh-certificate-v0/BandNames.lean) | A common refinement or a narrowing rule exists in every application. |
| What survives of two FTC directions at a finite scale? | [TaggedSplit](../mesh-certificate-v0/TaggedSplit.lean), [FiniteFTC](../mesh-certificate-v0/FiniteFTC.lean) | The completed real FTC has been verified. |
| Can a contour recover a signed strict readout? | [PolygonStrict](../mesh-certificate-v0/PolygonStrict.lean), `polygon_signed` | Only the stated uniform midpoint and guard conditions; arbitrary uneven polygons remain distinct. |
| Does the circle calculation yield ordinary area? | [CircleSandwich](../mesh-certificate-v0/CircleSandwich.lean), [cross-grid comparison](../mesh-certificate-v0/CROSS-GRID-AREA.md) | An ordinary completed area interpretation is not established by the finite estimate. |
| Is the constructed number Euler's e? | [ProductName](../mesh-certificate-v0/ProductName.lean), modulus and escape statements | Identification with exp(1) is separate. |

For a theorem recognition card, use module + qualified declaration + pin, a plain-language query, exact quantifiers, hypotheses by kind (representation, local input, uniform guard, completion), and a typed link (imports, specializes, same conclusion with weaker assumptions, counterexample, or open bridge). Record verification at declaration level. Preserve the nearest false generalization. An old open note may be superseded only for the scope actually checked.

## Search and replay

- [root](root.jsonl)
- [binary-core-v0](binary-core-v0.jsonl)
- [irrational-name-v0](irrational-name-v0.jsonl)
- [mesh-a-m](mesh-a-m.jsonl)
- [mesh-n-z](mesh-n-z.jsonl)
- [recovered-foundations-v0](recovered-foundations-v0.jsonl)
- [source-derived-division-v0](source-derived-division-v0.jsonl)
- [tree-receipts-v0](tree-receipts-v0.jsonl)

These JSONL files store file paths, source hashes, replay status, resolved imports, candidate names, and actual axiom output for explicit print commands. Search from this directory with, for example, `rg -i 'endpoint_band|signed_budget|Classical.choice' *.jsonl`. There may be no match for a theorem that lives outside the pinned project tree. The [replay script](replay-project.py) takes a directory with the pinned project subtree and a fresh output directory, as in `python replay-project.py ../ /tmp/proof-replay --lean /path/to/lean`. Use the pinned checkout for exact baseline comparison. Each module can also be read from the immutable snapshot by opening its relative path. Use the separately curated [family](../FAMILY.md) and [mesh index](../mesh-certificate-v0/INDEX.md) to distinguish reusable modules from exercises, counterexamples and historical branches. Replay is per module with resolved import roots; don't collapse competing benchmarks into a single namespace.

## First reductions after the audit

- **FiniteFTC, unchanged interface:** all five theorems now print no axioms on stock Lean 4.19. The proof replaces broad arithmetic automation with explicit signed-pair cancellation; original import and public declarations preserved. SHA-256 `c8470a1bc018ebdaeb71b638b419684271c339bac94d5ab82874b352fc4f2950`. Int/Nat representations and structural induction remain.
- **TaggedSplit, same statements:** [TaggedLighter](../mesh-certificate-v0/TaggedLighter.lean) removes Quot.sound from the five counterparts without removing propext. [TaggedPairs](../mesh-certificate-v0/TaggedPairs.lean) checks a changed credit/debit representation with no reported axioms; its local distance certificate is different, and the full equivalence bridge has not been checked. Neither is the completed integral.
- **Strict readout and endpoint transfer:** [LeanReduction](../mesh-certificate-v0/LeanReduction.lean) proves both without tactic blocks or reported axioms. Readout transport does not need density, strict-to-weak conversion, or upward closure. It still needs comparability, the mixed cross-bound, and narrowness; dropping them indiscriminately permits countermodels. Endpoint transfer uses only a local extension law and a chain recursor; it does not supply that law for a numerical application.
- **Why audit tactics instead of banning them blindly?** The existing [TacticDependencyControl](../binary-core-v0/tactic-free-six-pass/TacticDependencyControl.lean) compares default simp/omega, an explicit term, and simp restricted to that same term. Some tactics use broader lemmas than needed, but an explicit term can still mention an axiom-dependent library lemma. Recheck the exact theorem and its axiom list after each change. A useful order is to replace automatic instances or broad rewriting, minimize imported lemmas, audit explicit hypotheses, and only then simplify representation. Proof length alone is not a dependency metric.

`#print axioms` does not list parameters, type-class evidence, induction/recursors, kernel rules, or unproved interpretation bridges. Removing a mathematical assumption requires a stronger statement with a proof or a countermodel explaining why not. A no-axiom printout is not a proof from no starting rules.

## Follow-up

[Theorem basis and compatible import profiles](THEOREM-BASIS.md): current finite reductions, verified wrappers, and four frozen import environments.
