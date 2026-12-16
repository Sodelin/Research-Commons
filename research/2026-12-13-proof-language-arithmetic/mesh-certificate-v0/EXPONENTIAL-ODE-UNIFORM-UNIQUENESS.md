# Exponential initial-value problem in the uniform completed class

Lean 4.19.0. Three core lanes. No Choice or sorry.

- `UniformProductRule0440`: an explicit common eventual bound determines one product modulus, independent of the center or endpoint. Each actual completed successor has its own independent late numerical reading. `.uniform` proves the usual product derivative formula on the indicated completed charts.
- `ExpUniformStocks0440` and `UniformStockManagement0440`: construct the single stock needed for the reflected exponential and its derivative, and merge stocks without dependent sample choices.
- `UniformDerivativeContinuity0440`: a uniform derivative with a bounded derivative range and admitted ordinates yields uniform continuity on the chart. The nonapart case uses equality of the actual completed cuts; it does not assume trichotomy or attempt to divide by zero.
- `ODEUniformUniqueness0440` derives the normalized product's zero derivative from the original equation in a uniform completed class. `ODEStockUniqueness0440.Solves` assumes uniform two-endpoint derivative y′=y, y(0)=1, and one eventual bound for the solution on the bounded closed chart. `.exponential` proves constructed exp belongs to this class; `.unique` proves it is the only solution. Uniform continuity is derived, not an additional premise.
- `SelfODEStockStep0440.ordered`: the equation itself propagates an eventual left bound M to 2M+3 across a sufficiently short ordered cell, with one radius fixed before the endpoints and no pre-existing global output bound. This supplies a local step toward removing the remaining stock assumption. The complete bounded-chart stock theorem and the general ordinary pointwise derivative upgrade are not claimed.

Replay SHA-256:
```
439df1b2f92cb244b3deace15be640a36c8f9ee06afe936c82c05661fefa93f7  UniformProductRule0440.lean
46d840c20f407fbf4508ed3399817676e72caa67b0a1eb611a973c7f0299c314  ExpUniformStocks0440.lean
08d0932727efac2653d92ade289333b0ecd19bbc37f93448fd4e1e39cd243bbc  UniformStockManagement0440.lean
40b90e2e5ef5725fd93af2f9047f2ad1a7c1f54939c5784f7dffcf833f7f275b  UniformDerivativeContinuity0440.lean
6a168eea94ceb479c9bae876e0fde5c7a59ee0953180bee5fb8a81c16b14276b  ODEUniformUniqueness0440.lean
f308a86f02c17bb7d3088e46182ac119cfc271b82d16f4d67b718acb81349c29  ODEStockUniqueness0440.lean
19b254b851594b45646661ba352d7c028edb0f98cba8f276e15ae004a5d3d5ff  SelfODEStockStep0440.lean
```
