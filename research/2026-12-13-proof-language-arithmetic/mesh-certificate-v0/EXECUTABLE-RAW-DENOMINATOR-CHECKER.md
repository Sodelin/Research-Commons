# Executable raw denominator checker

`ExecutableRawDecision.run` is a Lean function returning actual data with a proof of its meaning: a reciprocal scale and verifier tree, an exact rational zero of the original polynomial, or two oriented support bracket endpoints whose narrowing yields a bounded represented zero of the original polynomial. The input is a raw signed-stock rational row and an ordered rational interval, not a supplied multiplicity certificate.

The executable pieces are independently audited:

- `ExplicitSupportExpose1940.lean` verifies the rejection-to-sign-event step at the exact scale computed in the program.
- `ExecutableStepMesh1945.lean` constructs a typed finite exact grid as executable data, without axioms or choice. A worked grid has sixteen leaves.
- `TypedGridController1945.lean` and `TypedComputedController1945.lean` package the guard marker and exact root-side witnesses; `ComputablePositiveGuard1945.lean` materializes the verifier tree instead of stopping at an existence proof. The final raw function returns that actual tree on its positive branch.
- `ExecutableRootRefine1945.lean` refines either bracket orientation on demand and verifies containment and maintained signs. The computed squarefree support of (x²−2)² yields a concrete bracket after four bisections from its known sign bracket.
- `ExecutableRawSmoke1945.lean` actually runs the raw function: a padded zero polynomial returns an exact zero, a nonzero constant on a singleton returns a tree accepted by the verifier, and a linear polynomial with an endpoint zero returns that endpoint. The attempted nontrivial end-to-end bracket example for 2x−1 on [0,1] did not finish within an eight-second test budget. No runtime or efficiency guarantee is asserted.

The integrated function and certificate proofs replayed on Lean 4.19.0 and use only propext and Quot.sound. This is an executable Lean source interface, not a packaged external binary or CLI.
