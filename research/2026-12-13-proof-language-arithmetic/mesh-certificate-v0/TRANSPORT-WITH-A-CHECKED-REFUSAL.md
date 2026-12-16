# Proof transport with a checked refusal

The object proof grammar contains right-zero, right-successor, reflexivity, symmetry, transitivity and congruence. Lean checks that a certificate translates to equality in every model supplying the two operation laws. It checks two complementary cases: every closed tally admits a left-identity certificate, but the open left-identity sentence is not derivable in this grammar. A two-point model with identity successor and left projection satisfies both operation laws, yet assigning true to the free variable refutes left identity. The same sentence is valid for every ordinary natural-number input.

The three audited declarations have no reported axiom dependencies in Lean 4.19.0. Models explicitly supply the two local laws; host typing, evaluation, equality and induction are not deleted. This is one interface with a replay and a refusal, not an interchange format for all Lean proofs or a proof of the other packet's transferred statements. Incremental aggregate compiled; no archive-wide cold build.
```
a8ef5575548510a24b6210a2700f1de34bcf1d8b56849072721dc9e613df6d5d  RewriteTransport0720.lean
a87fe8622a281608fc623eee0d6a2e22a337419bca92e477750c85270bb853e2  RewriteTransportFlatIntegration0720.lean
```
