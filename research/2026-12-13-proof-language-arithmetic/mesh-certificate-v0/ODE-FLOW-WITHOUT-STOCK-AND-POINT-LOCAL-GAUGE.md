# Stock-free exponential flow and point-local gauge

Lean 4.19.0. Three core lanes and root replay.

- `SelfODEStockGlobal0445.stock`: the equation itself yields one bound for every completed solution value across the bounded nondegenerate chart. A finite fine tree is chosen once; propagate the bound to seams, endpoints, and each interior point. There is no primitive global stock or decidable ordering of completed inputs. `ODEWithoutStock0445.automaticStock` also covers degenerate rational charts.
- `ODEWithoutStock0445.exactFlow`: actual uniform completed (F′=F) on a bounded closed chart implies (F(Y)=exp(Y-X)F(X)), including reversed and coincident endpoints. No separate continuity, bound, nonzero initial value, orientation, or sampling is assumed. `.unique` with (F(0)=1) returns the constructed (exp).
- `ScalarExpODE0445.initial` and `ScalarExpAll0445.uniform`: (F(T)=exp(KT)) supplies a solution of (F′=KF, F(0)=1) for arbitrary completed (K), without an input decision of sign or whether (K=0). This is existence for arbitrary coefficients; the uniqueness result above is for coefficient one. These results use propext and Quot.sound, not Classical.choice.
- `PointLocalSecantGauge0445.divide`: replaces the common derivative radius with a center-specific radius plus an explicit binary bisection bar. Constructs finite tagged leaf receipts for actual two-point secants. `PointLocalSecantTelescope0445.splice` sums the width errors against the actual endpoint increment. `.flat` proves a zero point-local derivative forces equal endpoint names for rational endpoints, and `PointLocalRationalConstant0445.agreeOnRationals` transfers the one chart-level bar to all rational subintervals. The explicit bar forms do not use Choice; `.flatClassical` discharges the bar separately with Classical.choice, and its axiom audit records that. This is not a proof that arbitrary pointwise differentiation automatically supplies a uniform radius, or yet the ordinary one-moving-endpoint uniqueness theorem for arbitrary completed abscissae.

Replay SHA-256:
```
9c7921b40023558b8658523e6ecfddb3bcc736d5d53194918fb21cad814fd852  SelfODEStockGlobal0445.lean
c58082aa7587b322f01df3a9cafa5b95f0478d8edf198d7306b4ff7a5db3fdc0  ODEWithoutStock0445.lean
6ffdba86c57d0eb792b596b34f719ef7b7b9e06c3605dab684cee23cb62386d2  ScalarExpODE0445.lean
d09decd835a4d021561097d07426085ac7cd14ad5fb7f50aa8d19f2d3b497600  ScalarExpAll0445.lean
aa2e732aa4c3ae281798b62ccca81e95383e5845f5e6a582d50cb9e0dbf57a52  PointLocalSecantGauge0445.lean
f26639c6c3284695a9d70117c20278837048c00df0012c88649562faba1b48c6  PointLocalSecantTelescope0445.lean
f8aee0dedaf04b0a3df4154138a84c0f84273d4cb935faf99d64eb3bf5e9e42b  PointLocalRationalConstant0445.lean
```
