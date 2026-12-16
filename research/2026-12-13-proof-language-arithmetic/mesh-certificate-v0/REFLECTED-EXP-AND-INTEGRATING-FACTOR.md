# Reflected exponential and the integrating-factor reduction

Lean 4.19.0 kernel replay; three core lanes plus root integration. No Choice or sorry.

- `ProductRule0430.limit`: completed named local product derivative, with separate continuity initially stated. `DerivativeContinuity0435.increment` gives the exact signed increment as displacement times the actual secant. `.localContinuity` gives continuity for apart probes from convergent secants; `.product` drops the separate continuity premise in that local product rule. `BoundedSecantLipschitz0435.close` only needs an eventual secant bound. The nonapart case separately needs respect for agreement of representations; it is not manufactured from punctured evidence.
- `ExpReflectedDerivative0435.uniform`: the actual independent completed secants of exp(−t) approach −exp(−t) with a uniform modulus on a bounded window. `ReflectedRangeFTC0435.uniform` exact codomain reflection for arbitrary uniformly differentiable primitives. `ReflectedExpIntegral0435.actual`: real tag-mesh integral of exp(−t) equals exp(−X)−exp(−Y), expressed as the actual difference of the two reflected primitive values.
- `IntegratingFactor0435.flow`: if the completed product exp(−phase)·F has a uniform zero derivative, then F(Y)=exp(phase(Y)−phase(X))·F(X). No supplied inverse or orientation of endpoints. `.unique` uses equal initial values. `NormalizedExponentialIVP0435.uniqueFromNormalized` gives F(T)=exp(T) from that precise normalized premise and F(0)=1.
- `IntegratingFactorCancellation0435.completed`: the completed product derivative candidate cancels exactly when the factor derivatives are F and −exp(−t). This is not a uniform transfer of the local product limit. The missing ODE theorem is to derive the uniform zero derivative of the normalized product from the input equation in the stated scope; ordinary pointwise-to-uniform upgrade is also separate. No full ODE uniqueness by relabeling a premise.

Replay SHA-256:
```
91dad20036a1382dd23ca57ba0f7d4bff16602ca0eb6d25839be15f47cb6de38  ProductRule0430.lean
7421be9a0c8dd985c38d417ee37ba23f2fd3561de178edc89f8aff3dceb27cad  ExpReflectedDerivative0435.lean
4c8d5d0466b1670f597f113dfa28bf108c15f2a5fbee98fcc52771195c9050bc  ReflectedRangeFTC0435.lean
47b9512fb1c291040be97a302ff26691b39e14e2a591303ac9ca1595196d91ee  ReflectedExpIntegral0435.lean
99eec69a519b4eaa403c9604460dbe8d58ed2970d19bfc5730347eff7ba802f9  DerivativeContinuity0435.lean
2e5c068a5c164b1c24b7cea6f2846441aabb33a6e4c092159f51f4bc6b5edcba  BoundedSecantLipschitz0435.lean
6554ff8e6482f337be15110f641d9a815c9450c670ee4e888778a49da64f6ba0  IntegratingFactor0435.lean
124b084aa791a291ab3b6242078075bd4451b84997cd7338b9dfab8323845c7c  NormalizedExponentialIVP0435.lean
20758da0d320ccc83c18753d24dca9c2a3545296595147f3be737cea747e9f71  IntegratingFactorCancellation0435.lean
```
