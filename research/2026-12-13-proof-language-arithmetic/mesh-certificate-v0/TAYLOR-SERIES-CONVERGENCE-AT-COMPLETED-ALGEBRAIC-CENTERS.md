# Taylor series convergence at completed algebraic centers

Lean 4.19.0 (6caaee842e94), 01:10 UTC. Eight source files independently replayed with exit 0.

- [CompletedTaylorAtRoot0110.lean](CompletedTaylorAtRoot0110.lean): for a certified named algebraic center and a live denominator of known intrinsic order, one strict rational window suffices. Every independently completed evaluation input in it has convergence of the Taylor prefixes, built from the individually completed compiler coefficients, to the regularized rational quotient. This is the infinite-order limit of the finite Taylor prefixes, not just a finite remainder identity.
- [ActualTaylorConvergence0110.lean](ActualTaylorConvergence0110.lean): for the zero-deflation numerator, the series also converges to the actual normalized original quotient wherever the endpoint denominator has the certified puncture guard and the target meets the indicated local proximity.
- [RationalResidualGrowth0110.lean](RationalResidualGrowth0110.lean) and [RationalGeometricError0110.lean](RationalGeometricError0110.lean) bound the finite residual by one geometric majorant, derive a half-step contraction on a single chart and provide an all-order rational geometric error. [CompletedTaylorConvergence0110.lean](CompletedTaylorConvergence0110.lean) transfers the estimate to independently completed data. [RationalMassAutomatic0110.lean](RationalMassAutomatic0110.lean) supplies explicit majorants for individual rational lists.
- The revised [IntegerTaylorAuto0105.lean](IntegerTaylorAuto0105.lean) also removes choice from the previous automatic rational-radius proof.

Main convergence theorems use propext and Quot.sound, not classical choice. This is local power-series representation for guarded, regularized rational polynomial quotients; it does not assert an optimal convergence radius, global analytic continuation, a full Laurent theorem, or the general fundamental theorem of calculus.
