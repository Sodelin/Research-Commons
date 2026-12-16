# Contracted charts and Taylor convergence transfer

Lean 4.19.0 (6caaee842e94), 01:05 UTC. Three sources independently replayed with exit 0.

- [ContractedNamedChart0105.lean](ContractedNamedChart0105.lean) derives one small rational window about a certified named algebraic root. Every pair in it meets any prescribed displacement bound and a common strictly positive guard for the deflated denominator. No rational representative of the root is required.
- [CofinalError0105.lean](CofinalError0105.lean) transfers an order-uniform geometric error estimate from one cofinal pair of rational witnesses at a time to the independently completed Horner prefixes and target, using their Cauchy proofs. It does not assume a selected sequence. The corresponding rational error estimate for general completed-center coefficient rows remains a separate obligation.
- [IntegerTaylorAuto0105.lean](IntegerTaylorAuto0105.lean) derives the local denominator margin and unit bound for the integer-row convergence result from the single explicit small-radius inequality and nonzero constant denominator. This proof currently uses Classical.choice; the chart and transfer use only propext and Quot.sound.

No general analytic continuation or completed-center infinite Taylor convergence is claimed.
