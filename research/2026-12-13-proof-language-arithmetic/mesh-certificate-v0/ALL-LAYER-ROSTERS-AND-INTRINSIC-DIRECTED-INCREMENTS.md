# All-layer rosters and intrinsic directed increments

**2026-12-15 14:10 UTC.** Independent Lean 4.19.0 replay exited 0; all 21 named axiom probes are clean.

- [Roster alignment](MasonRosterTrace1410.lean): for a certified roster and any coefficientwise proportional initial row, every actual derivative-strip state aligns with the corresponding peeled roster under explicit nonzero scalar receipts. Readouts recover the entire peeled degree sequence. It is not automatic factorization of arbitrary input.
- [Raw scale](MasonStripRunScale1405.lean), [quotient degree profile](MasonStripProfileScale1410.lean), and [peeled readouts](MasonStripFactorRead1410.lean): independently proportionally recoded raw rows agree on zero rejection, all residual degree reads, and all actual emitted quotient degrees. The cap at the next state and the squarefreeness test are likewise invariant where their live hypotheses are met. Equal degrees are not equal coefficient rows.
- [Intrinsic directed increment](IntrinsicDirectedAnchor.lean): two unrelated admissible zero-left padded extensions give the same increment between any represented endpoints in the original interval. No decision or witness of endpoint order is needed for this equality, composition, or reflection. Matching a particular directed legacy reading uses the corresponding orientation witness. This retains the integrability and represented cut data of the existing interface, not an arbitrary real FTC.

```text
70d7f8521d4e59e5863f7d13d1b6975d6bcefe81899ce6e7dc8c2a90219a47b2  MasonStripRunScale1405.lean
64a7f746c787577cc21fade266104ff080e06978146f5f0b1190a31d75477cd7  MasonStripFactorRead1410.lean
1c59fa05fad52191f347e8dc0fad16a442d7f8a456d07ee1dcb940e258a89b4f  MasonStripProfileScale1410.lean
87e6619160e76c6024e8f6dd3bca34960be247c89de8a7bf66ac15fa2fb4aca9  MasonRosterTrace1410.lean
1a50533bdf8becf2895fb0143045bc04c0ca8a5b5de1b72868a41fabd57fe5cc  IntrinsicDirectedAnchor.lean
```
