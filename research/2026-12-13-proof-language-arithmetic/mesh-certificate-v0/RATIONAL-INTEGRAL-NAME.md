# Rational Lipschitz sampler to an integral name: checked

This closes the missing constructor in [the conditional mesh-name adapter](MESH-NAMES.md). [RationalMesh.lean](RationalMesh.lean) constructs the finite comparison data from the sampler rather than requesting it as an additional premise.

## Input scope

A sampler on the rational unit interval returns a signed fraction with a positive denominator for every queried rational coordinate. Equal rational coordinates must yield equal rational values, expressed by cross multiplication. A supplied nonnegative integer rate bounds height variation on each rational grid; the Lean contract states the usual Lipschitz bound after clearing the denominators. An ordinary rational-valued Lipschitz sampler admits this input description by taking an integer upper bound for its Lipschitz rate. No derivative, sample interpolation assumption, or family of comparison receipts is supplied. Other bounded rational intervals can be handled by affine normalization; this file proves the unit-interval case.

## What the file proves

- Gather every required height denominator on each finite grid into a positive common denominator, including the endpoint. Lift signed heights exactly. The collector uses a product; no claim of minimizing denominator size is made.
- Pass two independently tagged rational grids to a common horizontal grid and a common height scale. Prove that the old tags still read the same values and that the two sums rescale exactly. Outside the physical interval the comparison sampler is clamped to the nearest endpoint, so no regularity outside the unit interval is assumed.
- Apply the checked shared-grid bound and cancel the positive clearing factor. The exact readback compares the original rational totals. Any two meshes with the stated physical width caps agree to the requested reciprocal precision.
- Produce one explicit rational approximation at every stage and prove the later values agree to any requested precision. A separate theorem checks agreement against independently chosen admissible tagged partitions, not only the producer's uniform meshes.

The geometric interval and stage are independent of the height denominators. The Cauchy name is a sequence with a proof of its precision; it need not converge to a rational number. This file does not construct a completed real number type, claim integration of all bounded samplers, or derive slopes or integrals from bare logic without mathematical assumptions.

## Verification

Stock Lean 4.19.0, Init through TaggedAgreement and MeshNames. Exact source SHA-256 78a8f81bb11f681dc260ea838896052f8acaa98fac85d5ecadb7a8c8821e1203, exit zero. The key printed results are rational_agreement, input_name and input_independent. They inherit propext, Classical.choice and Quot.sound through the currently reused finite proof; no sorryAx. The producer itself computes with exact integer operations, and no choice of an arbitrary comparison receipt is passed into it.
