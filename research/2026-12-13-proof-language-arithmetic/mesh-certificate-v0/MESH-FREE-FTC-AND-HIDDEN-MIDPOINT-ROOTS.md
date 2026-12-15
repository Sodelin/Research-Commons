# Mesh-free ordinary FTC and hidden midpoint roots

Lean 4.19.0 independently replayed all files below with exit 0.

- StructuralOrdinary.checkedSquares now feeds an accepted structural check plus exact evaluator equality directly into the ordinary FTC theorem for the original polynomial quotient. No old verifier tree for the original syntax is required. The example uses one leaf for the square component on [-2,2]; the Boolean evaluates true, and the statement applies to every polynomial numerator and every ordered interval. The original quotient slope, not a compact substitute, is the conclusion.
- StructuralOrdinary.evenNoMesh covers every positive constant plus a finite list of nonnegative even-power terms for arbitrary polynomial numerators, without constructing a denominator mesh. It uses the verified direct margin. CompactEven1955 independently proves exact evaluator equality to Horner evaluation in x² for arbitrary coefficients, signed inputs included.
- SquareListMargin gives the exact positive-constant threshold for the margin-only check, sharp for an empty list. StructuralOrdinary.fromNumericSquares transports it into calculus only after an all-input alias to the original polynomial has been proved. No claim is made that reciprocal subexpressions are safe merely because their totalized numerical evaluation was used in a sum of squares.
- For the quartic (8x²−16x+7)² on [0,2], the squarefree support is positive at both endpoints and negative at the midpoint. Lean checked the whole-interval miss and both half-interval crossings, and certifies distinct roots of the original quartic in [0,7/8] and [9/8,2]. This is a regression for a future adaptive search, not a universal midpoint-search theorem.

The main declarations report propext and/or Quot.sound, without sorryAx or Classical.choice. The interval disjointness and compact form evaluation reduction are axiom-free. This is the existing ordinary rational-quotient FTC interface at represented endpoints, not full unrestricted calculus.

- `StructuralOrdinary2000.lean` SHA-256 `122fc60e799941fe44cab1c6b2bf4eede344d140fdc95f01c0048a690e0e2e18`
- `SquareListMargin2000.lean` SHA-256 `e21a1df063b5d9c5478b61a5ba7836ea9eede934f89ad286ec95c2f8e6b418dd`
- `CompactEven1955.lean` SHA-256 `a4a3d76378819615591f3e0c58241c9e98b53e6cd75275933b10f0c40d9576ab`
- `SignedMidpointFixture2000.lean` SHA-256 `bfd4b60ae54c35ce33c50a004d552ee7b167d5b6b5f16e911abf4e4e2b0721f6`
- `SignedDisjointRoots2000.lean` SHA-256 `314370ef4b4a154a3f0da0595e526393cfcb061514ef18237f5c2fa255a5bccd`
