# Eager affine compilation, triangle recursion, and quotient FTC

All six files independently replayed in Lean 4.19.0 with exit 0.

- The eager adjacent-sum splitter is now part of the actual recursive checker. Lean verified exact Boolean equality with the reference checker for arbitrary degree, bounds and finite depth given the declared control vector length. The combined end-to-end path also eagerly compiles each intermediate raw affine control list; both eager layers have exact equality to their reference definitions. Successful checks yield the same ordinary quotient FTC for the original coefficients and rational window.
- The shifted quartic again rejects at depth eight and accepts at nine, with the original quotient FTC. A genuine degree-eight near miss, which compiles to nine-degree controls in the present representation, now rejects at depth one and accepts at two in the eager path, with a checked FTC theorem. Its threshold is sharp for the stated certificate: the original polynomial equals the lower bound at 1/4, so a larger reserve cannot pass at any depth.
- A separate exact trailing-zero compactor preserves every coefficient, rational evaluation and exact zero, and yields the least coefficient-list length among equivalent lists. That lemma is not yet wired into the eager runner; the degree-eight sample used ten controls. No timing conclusion beyond the bounded replay samples.

Fixture acceptance booleans are kernel `decide` results without axioms; main proofs use propext and/or Quot.sound, not native trust, Classical.choice or sorryAx. This is not a universal complexity or fixed-depth acceptance result.

- `BernsteinTriangleRunner2100.lean` SHA-256 `57b0b2b50bf994a7255dd582f126368b62dabe788dbce4788b253df8507fe805`
- `HigherDegreeNearMiss2100.lean` SHA-256 `de62f7f8dde63fff4b6575115236f891c8d9ad6a791b59cb21a293c82c214a5e`
- `TriangleDegreeEight2100.lean` SHA-256 `8d71024afc7a008a7eea72253074539fb38467bd19b3f8e35e87333cca521b9c`
- `BernsteinEager2100.lean` SHA-256 `f76e303db481b4b9477bf0b741dce9f5c4cc7a96582b923725f6e57b49b949cc`
- `RawExactDegree2100.lean` SHA-256 `1651b8b191eab97cc6383558471561f79c61a68b1be3eca71690f4dd3caff270`
- `EagerBernsteinFTC2100.lean` SHA-256 `5beac5f52f878c4488d23594f9a491f001e729b89269475e0b367e7c537d93c5`
