# One whole integral and a local derivative

[TubeSweep](TubeSweep.lean) derives supply on every positive represented subwindow from supplied solid meshes on the whole window. An interior interval contains a tag obtained from a fine mesh, so neither dense rational tags nor a separately chosen evaluator is needed.

[TubeSlope.interior](TubeInterior.lean) starts from one supplied Cauchy integral on the whole interval and local Cauchy coherence of graph readings at a strictly interior represented point. It derives the completed local ordinate, the needed local and prefix integral readiness, and strict convergence of the local and accumulated secants to that ordinate. There is no assumed primitive or global continuity, and no separate existence premise for the local windows. This theorem still requires strict interior placement, the named supplies and Cauchy conditions; endpoint cases under the same weak hypotheses are not claimed.

[Independent Lean 4.19 replay](ONE-WHOLE-INTEGRAL-LOCAL-FTC-RECEIPT.txt): exit 0; eight named probes, no reported axioms.
