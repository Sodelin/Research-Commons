# Local integral slope from rational grid tables

If every density reading sufficiently near a rational point lies inside a prescribed band, then every admitted tagged average on every sufficiently nearby interval lies inside that band. The endpoints can move independently. The finite estimate requires no global Lipschitz bound, no completed function, and no selected samples. Conversely, testing every nearby stage-zero grid suffices to recover local control: a one-cell table can use the point being tested as its tag. This tests infinitely many windows and remains sensitive to a single anomalous point.

For an individual nearby interval with a supplied Cauchy family, the same inequalities are strict lower and upper tests on its completed rational cut. A separate global Lipschitz specialization derives the Cauchy property and constructs supplies from local pointwise readings. Neither result constructs the real-endpoint accumulation function or proves an ordinary derivative at arbitrary real points.

The raw-grid converse does not transfer to completed integrals in general. For the usual Riemann integral a bounded isolated spike has zero integral; only the at-most-two positive-width cells incident to the spike can contribute, each by at most its width. This explanation is a hand observation, not a Lean proof here. The checked audit gives a separate abstract diagonal counterexample: even uniform absolute accuracy of integrals does not by itself bound the error after normalization by shrinking widths.

Stock Lean 4.19.0: all finite slope, stage-zero equivalence and diagonal audit probes report no axioms. Cut packaging reports `propext` and `Quot.sound`, not Choice or `sorryAx`.

Build after [affine secants and rational windows](AFFINE-INTEGRAL-SECANTS.md): [WindowSlope.lean](WindowSlope.lean), [SlopeConverse.lean](SlopeConverse.lean), [SecantAudit.lean](SecantAudit.lean), [RationalLocalFTC.lean](RationalLocalFTC.lean).
