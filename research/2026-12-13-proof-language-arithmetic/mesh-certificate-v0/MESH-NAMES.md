# A certified rational name from finite comparison receipts

This step connects the [general finite agreement theorem](TAGGED-AGREEMENT.md) to an actual rational approximation stream. [MeshNames.lean](MeshNames.lean) represents outputs by signed numerators and strictly positive denominators. A requested positive precision index stands for its reciprocal. Agreement is a signed, exact cross-multiplication test, with no quotient normalization or real limit primitive.

## Checked interface

For the unit interval, the producer uses the equal left-tagged mesh with one more cell than its stage number. Its output is the supplied rational sampler applied to that mesh. Lean checks that the output at any two sufficiently late stages meets the requested precision and, separately, that it agrees with any independently tagged partition whose maximum physical width meets the same threshold. The independent partition need not be a unit-tick mesh or use the producer's tags.

The premise that feeds those conclusions is a finite common-grid receipt for each admissible pair. It includes a signed common sampler, valid partitions and the scale readbacks for both rational sums, local variation budgets, and a proof the sum of those budgets fits the requested accuracy. The scale readback may use an additional positive clearing factor. The checked comparison cancels that factor exactly, so choosing unreduced or differently scaled output fractions is not itself a new approximation error.

Lean derives the rational agreement from the previously checked shared-grid bound instead of accepting it as an unexamined axiom. The finite receipts are needed only to prove agreement; the executable approximation stream uses the sampler and canonical mesh, not a search for pair witnesses.

## Exact remaining premise

The adapter is conditional. It has not been proved here that **every** rational sampler with a Lipschitz bound constructs those paired common-grid receipts. The denominator and rescaling lemmas already exist, but a uniform constructor must connect arbitrary finitely many rational readings and denominators to the exact common-grid budget. The name also does not assert convergence inside the rationals or instantiate a general real completion.

Stock Lean 4.19.0, Init through TaggedAgreement, exit zero chunk 6d67ee, source SHA-256 3a2ceb00413bf3bb5d1a51e15ddec770c2fb25db1400bb268c7657b91d2b4e8b. Direct name and independence statements print only propext; the finite adapter inherits propext, Classical.choice and Quot.sound from exact tagged arithmetic. No sorryAx.
