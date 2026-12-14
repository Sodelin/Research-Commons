# Integral cuts from a constructed straight-line density

For any signed integer slope and intercept on rational inputs, the defining equation itself supplies a reading at every rational point. The signed difference between two readings is exactly the input difference scaled by the slope; the intercept cancels. The least integer Lipschitz bound is the magnitude of the slope, derived rather than assumed. Equivalent rational encodings do not change which numerical readings are admitted.

The same construction now gives a full integral cut over every ordered rational interval and both strict cut addition laws at adjacent intervals, without taking pointwise supply, Lipschitz, convergence or a sampler as extra hypotheses. The ordered rational endpoints, rational arithmetic substrate, and given two integer parameters are still explicit. This does not identify the cut with the closed-form affine integral or prove differentiation or a general real FTC.

Stock Lean 4.19.0: `AffineGraph.supply`, `tilt`, `lip`, `saturated`, and `optimal` report no axioms. The final cut and addition report `propext` and `Quot.sound`. Nothing relies on Choice or `sorryAx`.

Replay after [rational window integrals](RATIONAL-WINDOW-INTEGRAL.md): [AffineGraph.lean](AffineGraph.lean), [AffineOptimal.lean](AffineOptimal.lean), [AffineIntegral.lean](AffineIntegral.lean).
