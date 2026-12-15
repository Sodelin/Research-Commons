# Certified multiplicity and overlap transport

**2026-12-15 14:15 UTC.** Independent Lean 4.19.0 replay exited 0; all 17 named axiom probes are clean.

- [Computed quotient shape](MasonRosterRemoved1410.lean) and [compiled roster](MasonRosterCompiled1415.lean): a certified roster makes the actual raw run accept and determines each emitted quotient coefficientwise up to explicit nonzero scalars. The emitted rows also recover the full residual degree profile.
- [Squarefreeness](MasonRosterSquarefree1415.lean) and [exact multiplicity law](MasonMultiplicityLaw1415.lean): every actual emitted quotient is squarefree under that single initial certified roster. At every depth of the actual trace, a factor of degree d and exponent e contributes d times max(e minus depth, 0) to the residual degree; the coefficient scan supplies d. This does not discover a roster from arbitrary raw rows or claim that the layers are irreducible.
- [Overlap transport](IntrinsicWindowTransport.lean): equality of actual ordinary integrals on all strict rational subintervals of a common positive rational band forces equality of every represented intrinsic directed increment there, without choosing endpoint order. The ambient graphs can have different supports and windows. Conversely, equality of all intrinsic increments on the same band recovers those rational ordinary integrals. Separately, same-tag inclusion on the smaller band suffices for transport across ambient growth when both graphs are integrable. These are results in the represented ordinary-integral interface, not an unrestricted real FTC.

```text
08036628852635aae71e41fe32ebd80058c032aca6b08b9ef833fceaf9ce1227  MasonRosterRemoved1410.lean
f03309849bc2ab7350fc69facf746a603adbeaf6251f58409ad0f8fe765d9700  MasonRosterCompiled1415.lean
1ac68cc704e0b3f17973e5388f339127ce71bdfe268c4703e4ce7797b8999059  MasonRosterSquarefree1415.lean
02438999f41fb782a9c44c201db4d7ac108cb012d9be27b35b684bb6e3b862e7  MasonMultiplicityLaw1415.lean
690a6001d65ed3d7cc5f2c7e39bcaaef5697fdf1e79a560c00eded77dc7642ea  IntrinsicWindowTransport.lean
```
