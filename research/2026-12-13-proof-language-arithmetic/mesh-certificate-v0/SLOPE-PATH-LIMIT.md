# One limit for all shrinking rational secant paths

Nolan Downard's derivation-language project. Builds on [exact short secants](REAL-NEGATION-AND-SECANTS.md).

Choose a rational point in the unit interval. At each stage independently choose a rational grid, a nonempty window containing the point, and any valid tagged partition of that window. The point need not be the midpoint. It may be the left or right endpoint, including on paths that alternate sides. The sampler has the same coherence and Lipschitz rate assumptions as before. Require the width times that rate eventually to fit any requested precision.

[The Lean theorem](SlopePath.lean) constructs a Cauchy name from the exact secant readings and proves that its class is the constant name of the sample at the point. Thus all admissible paths have the same limit, not just one chosen uniform refinement. The two-tail Cauchy condition follows by comparing both readings to the same rational sample at twice the precision. This is a rational-path result, not arbitrary real differentiation or the full fundamental theorem. The secants here are the exact normalized tagged sums. This file does not identify quotients of arbitrary real accumulation increments.

Lean 4.19.0 locally accepted the source, with its axiom report included. Source SHA-256: `a472281c9255824969118c1f21e02cc1f9b4cab71448a37183db44f80b4b86f7`.
