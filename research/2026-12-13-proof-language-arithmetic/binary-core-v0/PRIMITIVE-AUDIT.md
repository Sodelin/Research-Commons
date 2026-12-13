# Primitive audit: proof-language arithmetic

Requested research checkpoint for Nolan Downard. Status: source audit and proposed reduction, not a new Lean build.

| Notation or operation | Where it comes from | What is still used |
| --- | --- | --- |
| Arithmetic addition and multiplication on bodies | `Body.splice` and `Body.substituteArrow` are implemented by recursion on the constructors, not by calling natural-number arithmetic. `Transport.body_splice_value` and `Transport.body_substitution_value` independently establish the conventional arithmetic reading. | The free body grammar and its structural recursor; the transport theorems also use standard natural-number arithmetic on the reference side. |
| Equality of body actions | `observe_iff_equal` tests actions on every carrier; the identity test on bodies recovers the body itself. | Lean equality in the meaning of agreement, and substitution when reasoning about equal terms. This is observation recovery, not elimination of Lean equality. |
| Division/checker | `Contract.Valid`, `Term.eval`, and `Atom.test` evaluate with `Nat` operations. The package bridges from bodies to that reference. | The executable contract is not yet intrinsic end to end. A successful binary replay is not evidence that the reference reliance disappeared. |

## A smaller next test
Define agreement as evidence with only these clauses: empty agrees with empty; extending two agreeing bodies makes the results agree. Do not use Lean equality in the relation's constructors. Derive preservation by splice and substitution. Keep the theorem relating the new relation to Lean equality in a separate adapter. The recursor and logical rules used in the intrinsic proof must still be disclosed. A certificate that merely calls an equality routine or rewrites by an assumed arithmetic law does not pass this audit.

In signed hand arguments, a pair of nonnegative magnitudes can replace a primitive sign bit. Compare pairs `(p,n)` and `(q,m)` by comparing the two splices corresponding to `p+m` and `q+n`. This removes the sign symbol from that comparison, not evidence of which side is larger. Before claiming a signed arithmetic interface, derive that addition and ordering respect this relation. This note does not claim that theorem has been ported to the joint package or that such an encoding proves the signed RH estimate.

The goal is to try every remaining primitive, either derive it from the retained rules or give an explicit countermodel showing what is lost at the proposed weaker layer. Merely shortening the spelling of a rule does not count.
