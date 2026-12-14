# Adjacent-window addition without a sampler

For each precision, tables on two adjacent rational windows splice into a whole-window table at the same precision. Quantification is over all admitted tables, including independent coordinate and readout stocks. Rational saturation preserves the original numerical observations and their Lipschitz bound.

`WindowAddition.cofinal_triples` derives exact triples at every cutoff from pointwise table supply at every precision on each side. Whole-window supply is a consequence, not a separate hypothesis. With Cauchy control on both sides and the whole window, `WindowAddition.add_lower` identifies the whole-window strict lower cut with addition of the two piece cuts. General cut addition also checks the dual upper formula, and independent pairing gives a cancellation test. One initial match does not suffice.

Stock Lean 4.19.0: eight splice probes, six saturation probes and four join audit probes report no axioms. Window join and cofinal triples report `propext`; lower-cut addition and the more general compatibility criterion also report `Quot.sound`. No Choice, no global sampler, and no `sorryAx` in those results. The remaining proof obligation for unrestricted rational endpoints is to derive the window supply and Cauchy hypotheses directly from the input density assumptions, then connect to the real FTC.

Replay order after the existing integral-readout dependencies: `AdjacentSplice`, `SatLip`, `CutAddition`, `CutCancellation`, `JoinAudit`, `JoinAddition`, `WindowAddition`.
