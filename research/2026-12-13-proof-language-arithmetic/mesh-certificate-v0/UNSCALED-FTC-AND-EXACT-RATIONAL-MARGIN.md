# Unscaled quotient FTC and exact rational-margin criterion

For any original rational row and strictly ordered rational window, some finite signed certificate depth exists **if and only if** one fixed orientation has a uniform positive rational margin over the entire rational window. Both implications are kernel checked. A passing depth gives the exact certified margin leafMin divided by (dyadicScale × widthStock), and conversely signed rational separation supplies a finite computed depth. The new runner proves ordinary quotient FTC directly from those leaf values and never rescales or recompiles the original row. Its classification is identical to the direct rescaling runner, including the separate equal-endpoint route. The exponent is computed via binary logarithm instead of scanning candidates, but the leaf search size is unchanged.

Pointwise positivity over rationals is strictly weaker than a uniform positive rational margin. For f(x)=(2x²−1)², integer parity and descent exclude a rational zero. Explicit Pell pairs p/q in [0,1] instead attain the values 1/q⁴ with unbounded q. This exact arithmetic counterexample does not assume a real completion. It does not show that a continuous nonvanishing function on a compact real interval lacks separation.

Lean 4.19 independently replayed all six modules with exit 0. Main declarations use propext and Quot.sound without Classical.choice or sorryAx. The depth optimizer is minimal for its sufficient inequality, not for actual certificate depth. Authority for the genuinely real separation premise and ways to avoid full leaf enumeration remain separate questions.

- [Exact leaf margin](BernsteinMarginReadout2135.lean)
- [Unscaled proof and runner](BernsteinUnscaledFTC2135.lean)
- [Binary budget equivalence](BernsteinBinaryBudget2135.lean)
- [Raw rational margin transport](BernsteinRawUniform2135.lean)
- [Binary-depth runner and exact eventual success criterion](BernsteinBinaryRawRun2135.lean)
- [Strict rational positivity without uniform margin](RationalMarginAudit2135.lean)
