# Composable retagging and derived polynomial charts

## Verified scope

- `FlexibleBudgetComposition1730.lean`: approximate matching is transitive, with the same legal intermediate witness passed into the next certificate. Any finite nonempty chain flattens in the same sense, and source supply implies target supply. In the two-chart integral theorem no separate supply or integral is assumed for the middle graph. Source supply, the two local cofinal retagging certificates, chart geometry, and final integrability remain. The result is exact agreement of ordinary readouts; it does not manufacture a single pointwise composed tag rule.
- `NonnegativePolynomialChart1730.lean`: from the actual finite coefficient roster, a rational polynomial with arbitrary constant, nonnegative remaining coefficients and at least one positive nonconstant coefficient is a cofinal chart on [0,1]. A positive linear coefficient yields inverse separation rank j times its denominator; a positive term of exponent e yields j^e times its denominator. These are sufficient ranks, not a claim that every chosen term gives the least rank.
- `SquarePlusCube1725.lean`: the explicit t²+t³ chart on [0,1] also has a constructive direct inverse rank j² and a rooted direction-free represented endpoint substitution under the declared tag and integration hypotheses.

- `PolynomialChartScan1730.lean`: an executable scan returns an accepted inverse rank, or rejects exactly if no positive nonconstant coefficient occurs. The chart yields rooted substitution at arbitrary represented endpoints, assuming target integrability and legal rational preimage density; it neither chooses actual real points nor minimizes the rank.
- `MasonIntegralDecision1730.lean`: a Boolean test decides literal integer-polynomial divisibility using total GCD and coefficient equality. It handles zero, signs and trailing-zero aliases.
- `MasonClausePrune1730.lean`: each deleted clause has a verified dominating retained clause. DNF and dual CNF pruning preserve every coefficient over arbitrary finite expression trees; no global minimality is claimed.
- `MasonSharpScaled1730.lean`: the actual checker accepts `(u F², -u (F-v)², uv(2F-v))` for each positive-degree integer polynomial F and nonzero signed integers u,v. It is sharp exactly when the radical degree of F equals one plus the combined radical degree deficits of F−v and 2F−v. This is not integer ABC.

Independent Lean 4.19.0 replay: all seven modules exit 0. Of 34 listed probes, 24 report no axioms and ten report only `propext`; none report `sorryAx`, `Quot.sound`, or classical choice. This does not establish axiom elimination for the corpus.
