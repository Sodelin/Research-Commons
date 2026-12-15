# Reverse FTC: endpoint convergence and the remaining compactness input

Four Lean 4.19.0 modules replayed independently, all exit 0 with 20 named axiom-free probes.

- PrimitiveEndpointCauchy: the represented primitive law forces the two named endpoint images to be Cauchy. This removes independent convergence premises from reverse FTC. It also forces equal rational encodings to have equal primitive outputs in the interval; a third arbitrarily close distinct rational compares the aliases without assuming extensionality. Ordinary integrability, rational sample compatibility, the represented primitive law, and the ambient bisection Bar remain hypotheses.
- BarFiniteWitness0925: no hidden time or traversal data in the certificate. The finite subdivision has a certified leaf on every branch. Ambient Bar exactly states the reverse implication for arbitrary predicates. If the relevant join-closed predicate is decidable, constructing a failing branch needs no choice and no ambient Bar; for mesh existence one needs decidability of finite-certificate existence, not merely of a single leaf.
- LedgerGaugeReadout allows all rational stocks, numerators, and denominators to vary. Given cofinal supply over uniformly bounded width, independent late paired-ledger offsets yield the exact zero cut; no fixed rational candidate or reconstruction floor is needed.
- SpikeCutoffCardinality gives an exact duplicate-free enumeration for a bounded feasible cutoff interval of raw receipts, and arbitrarily many distinct fitting models for an unbounded tail.

See the [dependency map](REVERSE-FTC-DEPENDENCY-MAP.md) for the chain and excluded inferences.