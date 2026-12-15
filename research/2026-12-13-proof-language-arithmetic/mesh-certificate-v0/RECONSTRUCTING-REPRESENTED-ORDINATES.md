# Recovering represented derivative ordinates from rational samples

Four Lean 4.19.0 modules replayed independently, all exit 0 and all 18 named probes axiom-free.

- RationalOrdinateRepair removes the separate graph derivative law at represented centers. For each raw tag/value and neighborhood/precision it needs just one exact nearby rational primitive secant approximating that value. It derives the graph law from the independent represented primitive law by comparing against the same secant; the previous bisection coverage principle remains. Represented endpoint recovery still requires those two endpoint images to converge.
- EventualImageCauchy0920 shows that a Cauchy source needs a Lipschitz relation only on a region containing its sufficiently late samples. No global Lipschitz condition or total/selected image required. This supplies a tool for the remaining endpoint continuity proof, not that proof itself.
- LedgerGaugeLimit removes all changing stocks and grid choices from the sharp ledger bound for a fixed observed rational offset. With denominator D and width bounded by integer W, one actual same-table certificate at precision j>2WD forces the rational offset to be zero; hence arbitrarily fine certificates do so too.
- SpikeCutoffMinimum proves the exact smallest number of original receipts needed for uniqueness or inconsistency, and the executable basis attains it. Zero cutoff needs a single win at zero; positive unique cutoffs and inconsistencies need two.
