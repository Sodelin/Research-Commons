# Relational completed FTC and signed blocks

Lean 4.19.0 kernel replay. All scopes below are claims about the attached source, not merely finite samples.

## Reduction of the analytic input

- `GenericUniformFTC0430`: for arbitrary completed-point derivative graph and primitive, one uniform two-moving-endpoint derivative modulus on a bounded completed interval and support of rational interior tags suffice. Every sufficiently fine completed tree score approaches the same actual endpoint difference. The integral is the completed cut built from mesh scores (not a definition as a primitive difference) and equals that difference. No additional global continuity, selected sampler, or assumed integrability. These hypotheses do not follow just from ordinary pointwise differentiability in this package.
- `GenericDerivativeUnique0430`: on a nondegenerate window, strict secants arbitrarily close to each completed center exist, including one-sided at the ends. Two admitted derivative values of the same primitive have the same cut. Functionality is a theorem, not an input.
- `RelationalPrimitive0430`: even the primitive can be supplied as a relation. Test the uniform derivative relation on all independently admitted endpoint outputs. One local existential witness at each internal seam is shared by its two children; no global selection, primitive function, or assumed uniqueness. `ready` verifies convergence of the actual score aggregate to every admitted endpoint difference. `RelationalOutputUnique0430.singleValued` derives equal cuts for any two outputs of the same argument on a nondegenerate window with the stated support. Earlier/later anchored cancellation is separate.
- `CompletedIntegralSplice0430`: actual named integrals splice at any completed interior point; two primitives with the same uniform derivative have agreeing increments. `ZeroDerivativeUniform0430.constancy` derives constancy across a bounded closed interval from a uniform zero derivative, without asking for an orientation or symbolic equality of the input points.
- `ProductSecant0430.agrees`: exact product-secant identity on completed names, both orientations under actual endpoint separation. Width is not replaced by a fixed denominator or assumed uniformly bounded away from zero as the endpoints vary; the requirement is per secant. Passing this identity through the diagonal limit for the generic product rule and the ODE uniqueness argument are separate obligations. The analytic statements use at most propext and Quot.sound, no Choice.

## Multiplication without a supplied table

- `SwapFromProductSquareCore0428.productSquareIff`: in associative multiplication with identity e and s²=e, if i²=j²=s then (ij)²=s iff ji=s(ij). No global sign centrality, cancellation law, scalar arithmetic, or multiplication table. If s differs from e, the product-square law excludes commuting.
- `SignedCommutingBlocks0430.blockParity`: crossing two sign-changing blocks cancels; across an arbitrary static word the outcome is a Boolean parity of the crossings. It needs the stated sign commutations with its letters only, not a global center, no counter, and no physical time. These algebraic declarations use no additional logical axioms.

Replay SHA-256:
```
50bee7dd042d4b7b14bcef1cc940fe5555ba7e8589b123c07279b06ac0518b9c  SwapFromProductSquareCore0428.lean
ecb13b03de93e5d740f839d197d78e018fa5b89703a2cea6049b1cb29664e404  SignedCommutingBlocks0430.lean
811be1b05835b2f176a9bab7c778a5a494ccff56fbb3b3cbaa7fbdac7602a923  GenericUniformFTC0430.lean
68e9bc4867574930be450f33b6af1e1fcf15cbefa9071008b91506fe26e9b3e2  GenericDerivativeUnique0430.lean
b42f2f1e0fbb8e2dc267a80b155fd1525d676a5a416aaee24a6b86832c9aa5ca  ZeroDerivativeUniform0430.lean
00b7ee98e817029dd5814c27dfa7381207637a6072d95b720416c9f3587d7757  CompletedIntegralSplice0430.lean
6a32f9fb6b56dfa021908b4aca9733aaccf197a0e95baa05981bba9237363fa2  RelationalPrimitive0430.lean
5ef96eaffbeab7385f535d515e66e75e2faf9f03c098116e142442c7722eb8f4  RelationalOutputUnique0430.lean
d16eade5f584ed2ba0d91da0be9076936bf1339bed9ba11b6ba1538e722c3390  ProductSecant0430.lean
```
