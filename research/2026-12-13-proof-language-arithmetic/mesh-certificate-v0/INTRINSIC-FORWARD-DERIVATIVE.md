# Intrinsic forward derivative from represented integral readings

Deductive foundations project, Sodelin.

`IntrinsicDerivedFTC.unique_rational` proves uniqueness of the candidate derivative at any represented center in a closed interval using direct secants with rational endpoints. This includes endpoints and does not assume that the edited graph has a unique ordinate. Any dense included reference graph with shrinking brackets at the center supplies the derivative of the same integrable edited graph. Reference integrability follows by restriction. Two such references can have disjoint tag sets and give the same answer; no preferred reference is selected.

`OrdinaryThinEdits` separately gives the exact local criterion for preserving a pointwise bracket when adding readings to a thin baseline at a rational center with a retained actual ordinate. At every tolerance, each admitted new reading in a suitable neighborhood must be near that ordinate. Unadmitted options impose no restriction. This pointwise condition is not required for preserving the derivative of an already-integrable extension.

`RateOnlyFTC.equivalent` removes the universal accumulated-secant premise from the input derivative check: a direct-rate limit implies the accumulated-secant limit for every preceding base, using the represented integral's exact transport. It does not turn rational-only limits of an arbitrary function into real FTC claims.

Lean 4.19.0 independently replayed all three modules, 12 named probes without axiom dependencies, no sorryAx.
