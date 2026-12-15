# The fundamental theorem for a piecewise quadratic across zero

December 15, 2026, 06:45 UTC. Eight Lean 4.19.0 modules; 28 axiom-free probes in independent replay.

[TruncatedSquareFTC.both](TruncatedSquareFTC.lean) checks both calculus directions for the function that is zero on the nonpositive side and squares its input on the positive side. Its diagonal is zero on the nonpositive side and twice the input on the positive side. The result covers every strictly ordered represented real subinterval of every strictly ordered rational ambient window, including intervals crossing zero. The test secant from minus one to one has slope one half, and the exact endpoint increment is one. This is a verified piecewise instance, not an assertion about arbitrary differentiable functions.

- [TruncatedGerm](TruncatedGerm.lean) proves a global near-diagonal estimate, including the mixed-sign cases at the seam. [CanonicalSecantAway](CanonicalSecantAway.lean) derives stability away from the diagonal by using the exact quotient and the nonzero displacement guard. [TruncatedValueControl](TruncatedValueControl.lean) supplies an explicit window bound.
- [LocalSecantAdmission](LocalSecantAdmission.lean) turns a common value modulus, a common diagonal modulus, and uniform near-diagonal approximation into a packet. It derives the needed value bound by a finite rational net and derives the separated modulus; neither is an extra premise.
- [SpikeLadderSaturationPrice](SpikeLadderSaturationPrice.lean) proves the exact high-mass score saturation for arbitrary qualifying shifted ladders, using the exact [terminal crossing cost](SpikeLadderSaturation.lean).
- [PowerChoiceRank](PowerChoiceRank.lean) proves exact compressed-layer pricing: an independent augmented arrival forces all branches and needs zero decision bits, while a dependent augmented arrival needs one bit per previously reachable key in this protocol.

[Independent Lean replay](truncated-square-fundamental-theorem.log).
