# Thue–Morse: proof atlas and Discovery testbed

This bundle separates prior work, new Lean replays, hand proofs, and open questions. It is a working research edition, not a claim of world priority or a claim that the whole atlas was rebuilt at once. Nolan Downard directed the programme and selected Thue–Morse as the Discovery testbed. The new synthesis and code are AI-assisted. Existing proofs and libraries retain their original provenance.

| Track | Result and exact scope | Evidence |
| --- | --- | --- |
| Phase aliasing and first mismatch | Prior exact cofinal agreement/disagreement for different translates, arbitrarily distant prefix aliases, exact first mismatch for the triple-dyadic family | [Prior Lean at its immutable pin](https://github.com/Sodelin/Research-Commons/blob/d29e92f0f3474af82556769760aed00db4598972/docs/discovery/lean-bank/thue/ThueMorsePhaseAliasing.lean) |
| Scattered and adaptive phase queries | Arbitrarily late aliases preserve any realized finite deterministic adaptive transcript, yet disagree cofinally. No sound positive finite-trace certifier accepts the equal phase in the unrestricted model. | [Scattered.lean](Scattered.lean), [Adaptive.lean](Adaptive.lean), [replay](REPLAY.md) |
| Bounded phase recovery | Exactly ceil(log2 B) worst-case binary queries to identify an unknown phase in [0,B) for B≥1. | [Hand proof](BOUND-AND-LIMIT.md), [executed finite oracle check](adaptive_optimal_all_B.py); [Lean finite decision-tree optimality](OptimalTree.lean) |
| Matching-height theory | Sharp bound, exact equality family, first-hit corollaries, full matching maxima and digit recurrence. These are not the phase-alias problem. | [Sharp proof](https://github.com/Sodelin/Work-on-Samuel-Alexander-Research-/blob/e2502c82ab9a77c00543932f775a71e5374221f7/research/thue-morse/NEXT-INVARIANT.md), [full proof](https://github.com/Sodelin/Work-on-Samuel-Alexander-Research-/blob/19544a4d7608c8cc0d5a1205605c0f38631ca05f/notes/FULL-HEIGHT-PROOF.md), [digit recurrence](https://github.com/Sodelin/Work-on-Samuel-Alexander-Research-/blob/19544a4d7608c8cc0d5a1205605c0f38631ca05f/lean/SamuelAlexanderResearch/DigitRecurrence.lean) |
| Dyadic matching-height aggregates | Prior exact mean and arbitrary-cutoff digit scan. Second moment here: rational generating function conditional on the stated previously proved digit representation. | [Hand derivation and interpretation](SECOND-MOMENT.md), [BigInt certificate](check-second-moment.cjs), [consolidated programme hand notes](PROGRAMME-HAND-PROOFS.md) |
| Monochromatic progression first occurrences and juggling | Three first-occurrence formulas concern locations, not the already known maximal lengths. The juggling transfer is conditional on the original constraint graph, not unrestricted enumeration. | [Programme hand notes and provenance](PROGRAMME-HAND-PROOFS.md); [Joshi–Rust statement](https://arxiv.org/html/2501.05830v2#S3.SS2.SSS2), [Aedo et al. length results](https://doi.org/10.1016/j.tcs.2022.08.013). Exact progression Lean replay was not run in this bundle; the notes record the declaration names and pins. |
| Prefix certificates | Existing prefix certificate bank and verification; separate from matching heights and phase recovery | [Pinned prefix documentation](https://github.com/Sodelin/Research-Commons/blob/074809e4480070b30531360244053d86f58c4f9d/docs/discovery/lean-bank/thue/THUE-MORSE-PREFIX-NOTE.md) |

## Discovery's working template

For each research question, register (1) the exact observation, admissible domain and target; (2) named source theorem and pinned provider; (3) proof of the transport or exact residual; (4) a near miss that should fail; (5) hand / executed / kernel-checked scope; (6) a next question that would change the mathematical route. Here, a first-mismatch theorem does not instantiate arbitrary-phase aliasing. Likewise the unbounded alias witness cannot be assumed to remain in a finite phase interval; recovering the bounded phase needed a different use of the dyadic block lemma.

## Matching-height distribution follow-on

[Exact limiting law](HEIGHT-LIMIT.md): median 1, a tail of order 1/x, and distinct dyadic subsequential tail constants. Hand proof from the upstream Lean height theorem, not an end-to-end Lean distribution claim.

## Open work for this bundle

1. Compare fixed/adaptive queries, using the checked finite-B optimum as a benchmark, other candidate sets, and other automatic sequences without assuming the same optimal depth.
2. Matching heights: formalize the derived distribution and sharper arbitrary-cutoff rates. The exact law already shows why moments alone do not describe a typical start. Formalize the tensor lift and exact rational series with the pinned recurrence.
3. Reconcile progression and juggling items with exact public artifact pins; independently review the proposed 0011/1100 progression generalization before raising its status.
4. Before any novelty or submission claim, compare exact statement versions and confirm a public receipt for any submission.
