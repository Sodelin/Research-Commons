# Named secants: fixed windows and shrinking paths

For each strictly separated pair of Cauchy endpoint names, the actual normalized moving-integral readings are a supplied Cauchy family. Equivalent endpoints give equivalent rates. The proof uses the bounded supplied fixed-window framework and a strict separating rational, without assuming the rate has a limit.

For shrinking positive rational windows near a named real point, a local density trap forces every supplied family of exact secants to converge to the density name, in both strict tests. This also applies to named endpoint paths formulated by their eventual presence inside every rational neighborhood. The local theorem requires the trapping/continuity hypothesis and nonvacuous supply, but not a relative mesh-rate premise or a prior secant Cauchy assumption. It uses width-scaled inequalities on actual matching readings, not division of unrelated approximations.

The most general cut assembly for a supplied Cauchy family now also has no printed axioms. `NamedRate.cut` uses this replacement. The relative error audit shows why positive sampled widths may still fail strict positivity in the named limit. It also gives the joint cross-error condition for perturbed numerator and denominator readings.

Stock Lean 4.19.0: fixed quotient convergence, name invariance, full cut assembly, and shrinking-path claims report no axioms. The older `NamedSlope.completed` wrapper still lists `propext` and `Quot.sound`. This is a scoped derivative-of-accumulation result in the named-cut development, not the complete ordinary real FTC or a proof of its reverse integration statement. One next bridge is to show that an extended locally continuous density supplies the trapping hypothesis from its graph construction.

Replay after [width cancellation](INTEGRAL-WIDTH-CANCELLATION.md) and [named additivity](NAMED-INTEGRAL-ADDITION.md): [NamedSlope.lean](NamedSlope.lean), [SecantPaths.lean](SecantPaths.lean), [RateMotion.lean](RateMotion.lean), [CleanCut.lean](CleanCut.lean), [NamedRate.lean](NamedRate.lean), [RateAudit.lean](RateAudit.lean).
