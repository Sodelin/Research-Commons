# Reverse calculus by cancellation and exact replay

Lean 4.19.0, commit 6caaee842e94; six compiler exits 0. All 24 named probes have no axiom dependencies.

- RationalCancellationTransfer: ambient ordinary integrability makes strict rational subinterval cancellation uniform. Given exact agreement with primitive increments on all strict rational subintervals, this determines the represented-endpoint integral. The primitive needs converge only along the two specified endpoint approaches. The rational increment identity is an input; rational-only derivative checks do not establish it.
- RelationalIncrementFTC: one Cauchy increment relation suffices in place of separate Cauchy endpoint families. An actual mesh remainder supplies the increment relation at each depth. The local adapter requires exact cofinal refinement of independent endpoint differences.
- ReverseGraphRestriction0855: the smaller graph can supply all remainder witnesses; the enlarged window needs only Cauchy convergence. Its strict cuts agree with the increment relation. It need not supply any additional remainder witnesses or an independent supply proof.
- SpikeLadderFuel, SpikeLadderUnorderedFuel, SpikeLadderFuelRoundtrip: both raw receipt checkers can compute their replay budget from receipt count; any accepting replay needs at least that much fuel and agrees at the exact minimum. Generated ordered scripts and all permutations are covered. The generator still needs enough fuel to build the complete script.

No global reverse FTC, primitive existence, or general termination follows from these modules.