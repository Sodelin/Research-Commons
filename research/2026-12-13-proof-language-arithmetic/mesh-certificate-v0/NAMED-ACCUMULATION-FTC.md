# Derivative of a named-cut accumulation

For a bounded Lipschitz density with an admitted lift at a supplied Cauchy input name, accumulate from a supplied basepoint preceding the intervals. At arbitrary ordered positive-width named intervals shrinking to that input, the unique completed secant rates tend to the lifted density. The width-scaled rate is the difference of the two accumulated values, not just a separate interval integral. Endpoint and accumulation readings can be independently approximated.

A uniform separation-reflection property of the graph suffices to derive the local band condition for any admitted lift; in particular a Lipschitz bound gives that property. Conversely the local band condition fixes the value of any admitted lift, without imposing in advance that its output converges.

Scope: a version of FTC I within the named-cut model, under the stated bounded/supplied rational-window framework and the regularity and ordering hypotheses. This is not an identification with the standard library's reals and integrals or a proof of the reverse FTC. The rate family is uniquely pinned by the width equation; no globally chosen sample sequence is used.

Stock Lean 4.19.0: all principal results above, including the assembled derivative, full named/rational cut, and accumulation increment transport, report no axioms. This is an audit of Lean axiom declarations, not a claim that there are no hypotheses or logical substrate.

Replay after [secant convergence](NAMED-SECANT-CONVERGENCE.md) and [width cancellation](INTEGRAL-WIDTH-CANCELLATION.md): [LiftTrap.lean](LiftTrap.lean), [TrapRigid.lean](TrapRigid.lean), [LiftedFTC.lean](LiftedFTC.lean), [CleanIntegral.lean](CleanIntegral.lean), [NamedFTC.lean](NamedFTC.lean), [PrimitiveIncrement.lean](PrimitiveIncrement.lean), [AccumulationFTC.lean](AccumulationFTC.lean).
