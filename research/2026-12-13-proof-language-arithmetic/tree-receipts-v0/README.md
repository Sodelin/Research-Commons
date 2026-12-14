# Tree receipts: six verification and reuse checks

## One: checked core

[ReceiptTree.lean](ReceiptTree.lean) defines an executable bottom-up checker for a finite binary tree of supplied receipt lists. Each fork filters its own list by whether each child has a surviving row matched by the same Boolean parent-child test. Lean proves that the kept list consists exactly of the feasible root rows, and that a nonempty root list is equivalent to the existence of a compatible tree of local rows. This is the local tree contract. The separate [connected shared field argument](../SIX-LAWS.md) tells when those compatible rows represent one global assignment; the field encoding and that theorem are not part of this Lean file.

## Two: checked examples

One example keeps a single possible root in a branching tree. Another rejects both root alternatives because its two children demand contradictory matches. These are separate kernel-replayed computations, not demonstrations of the triangle case within a tree. The cycle counterexample remains in the hand audit.

## Three: shrink the separator, not the proof

For existence-only reuse, a subtree can report the set of shared-field profiles realized by its surviving rows, with one representative per profile if reconstruction is needed. This is enough whenever the outside test uses only those fields. It is the coarsest such exact summary when an outside tester may demand any particular profile: if a profile appears in only one of two subtrees, that demand distinguishes them. A checker that must return every witness, the first failing path, or the runtime cost needs a different summary. A Boolean root verdict alone cannot recover a typed witness.

## Four: preserve the chosen trace when useful

For deterministic evaluation, keep the actual queries and responses along the successful trace. Another context that agrees on those responses takes the same path and yields the same labeled replay recipe, even if queries are adaptive. That agreement is necessary for exact trace equality, not for the same final Boolean. A concrete witness can be moved to a new context only with an explicit transport, or rebuilt by replaying the recipe there. The Lean core does not generate this trace certificate.

## Five: reuse range evidence, not mass

This tree can host rational range receipts. A parent range applies to each actual descendant, but a parent mass cannot be spent twice. A split certificate must show its children are a disjoint cover and keep exact mass ownership. On crossing row and column cells, refine first, restrict the existing ranges, and pay each joint cell only its own mass. The checker can then join child brackets. A range certificate is reusable evidence; a mass receipt tracks an allocation. This is an application design, not a checked import of the analytic mesh.

## Six: count the right objects

For tagged ordered proof trees and independent children, a count refines the Boolean output: each root row contributes the product of its child counts, and distinct root row IDs contribute disjoint groups. The rule extends to a finite acyclic generator or an explicit depth budget. It counts tagged derivations, not distinct mathematical witnesses. Duplicate rows can certify the same quotient and remainder twice, and two references required to use the same witness must be counted diagonally rather than independently. This is a hand extension, not the current executable checker.

## Reproduction

Lean 4.19.0 x86_64, commit 6caaee842e94, Init only. Source SHA-256 cd86ab38526364ef9ef8069ab7b18d5790607075afc77dc991dc6d2a4a650388. Running `lean ReceiptTree.lean` exited zero. The two general statements print propext and Quot.sound; neither example prints any axiom. No Choice or sorry. Next Lean seam: return witness pointers and project passing rows to separator profiles, then connect the global shared-field theorem.
