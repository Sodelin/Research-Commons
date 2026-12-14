# Sampler-free integrals on rational windows

For arbitrary ordered rational endpoints, local existence of a value at each strictly interior rational point gives arbitrarily fine admitted tables, without a global selector or endpoint values. Equivalent rational representations are admitted by saturation, which preserves the Lipschitz bound. Empty intervals are allowed. A Lipschitz bound controls every pair of admitted tables at a denominator-independent precision cutoff. The cutoff is minimal for the stated sufficient mesh inequality, not necessarily for a particular density.

`WindowComplete.window_cut` derives a full two-sided rational cut. `WindowComplete.adjacent` derives the lower and upper cut addition formulas for two adjacent rational windows. It uses interior supply for each piece, not at the shared endpoint or separately on the entire window, and derives rather than assumes Cauchy control. These are rational-endpoint integral results, not a proof of differentiation or identification with the standard real integral.

Stock Lean 4.19.0: supply and Cauchy probes report no axioms. The completed cut and addition report `propext` and `Quot.sound`, not Choice or `sorryAx`. Replay the files below after the previous [window addition](WINDOW-ADDITION.md) and [cut](RELATIONAL-INTEGRAL-CUT.md) modules.

- [WindowSupply.lean](WindowSupply.lean)
- [WindowCauchy.lean](WindowCauchy.lean)
- [WindowDual.lean](WindowDual.lean)
- [WindowComplete.lean](WindowComplete.lean)
