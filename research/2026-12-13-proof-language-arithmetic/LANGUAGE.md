# Exact language v0: free proof actions

Use one atomic type A. Work under two *local* hypotheses x:A and f:A→A. Identity gives x:A. Implication elimination gives f(t):A whenever t:A. Implication introduction can discharge x and f to give a closed term of type (A→A)→A→A. The shipped fragment explicitly restricts bodies to the grammar `t ::= x | f(t)`. The theorem that all full simply typed lambda terms at this type normalize to these bodies is not part of this release.

Write `S(t)` for `f(t)` while inspecting a body. Define two transformations by the grammar, not by counting how many symbols appear:

```
splice(x,v)      := v
splice(S(u),v)   := S(splice(u,v))
scale(x,v)       := x
scale(S(u),v)    := splice(v,scale(u,v))
```

Splice replaces the initial input by v. Scale replaces each use of f by the action described by v. Thus x, S(x), S(S(x)) play the roles of zero, one, and two. Splicing is addition; scaling is multiplication. For example splice(S(x),S(x)) = S(S(x)) by two reductions. Divisibility is the statement that a factor witness exists: divides(u,v) iff some w satisfies scale(u,w)=v. Irreducible means neither x nor S(x), and every divisor equals S(x) or the original body.

Do two bodies describe the same action? Test with the carrier of bodies itself, initial value x and map S. Under this test a body evaluates to itself. Therefore equality in all tests implies syntax equality, and the reverse follows by substitution of equals. This is checked without function extensionality. Lean also checks that S(S(x)) is irreducible: a zero factor gives x, a unit factor leaves the other one, and two non-unit factors cannot give S(S(x)).

## What the word “deduced” commits us to
Start from identity, implication application and abstraction as the proof rules motivating the grammar. For the checked statements about *every body*, Lean also uses the inductive syntax of finite bodies, its elimination/recursion rules, and equality and its eliminator. No built-in Nat or number-theory rules occur in FreeProofAction.lean. “No named axioms” is a Lean dependency receipt for the printed theorems, not a proof with no logical or syntactic rules. Bare first-order validity ranges over one-element structures too; it cannot force an infinite carrier. Generating arbitrarily long finite deductions in a metatheory and proving existence of an infinite object in an object theory are different requests.
