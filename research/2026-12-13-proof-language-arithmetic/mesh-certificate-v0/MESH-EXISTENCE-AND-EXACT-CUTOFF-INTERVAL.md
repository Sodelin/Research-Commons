# When compatible local meshes exist

Lean 4.19.0, commit 6caaee842e94. Five independent replays exited 0.

- CompactLocalGauge: finite geometric balls yield a compatible positive mesh. With a dense subgraph of eligible tag/value pairs and a common minimum radius per requested accuracy, a finite cover follows constructively. Extra ordinates need not be eligible. The finite-cover and mesh hypotheses are not required in this uniform-density class.
- MeshCutObstruction0905: every compatible mesh preserves any cut respected by every eligible leaf. A prescribed rational Pell gauge gives every rational in [1,2] a positive radius, yet it permits no spanning mesh, whatever the graph and required mesh accuracy. This is a counterexample to pointwise existence for an arbitrary prescribed radius, not a claim that a different choice of admissible radii cannot fit a particular derivative.
- RationalGaugeLedger: arbitrary rational common shifts of a valid primitive ledger cancel exactly, even if they change the denominator and vary with requested depth. The existing remainder and its exact interval-increment relation are retained. No Cauchy condition on the drift or separate endpoint families is needed.
- SpikeCutoffInterval: any finite receipt list defines the interval of all monotone cutoffs compatible with it. An empty interval is equivalent to an exact conflict: a win at or before a nonwin. No global monotone model is assumed. The executable companion returns the least compatible cutoff or a particular conflicting pair.

The Pell witness inherits propext and Quot.sound; the abstract cut-preservation theorem and all audited public probes in the other three modules have no axiom dependencies.