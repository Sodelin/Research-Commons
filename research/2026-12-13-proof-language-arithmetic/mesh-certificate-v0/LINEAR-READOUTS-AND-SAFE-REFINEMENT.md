# Rational linear readouts and safe refinement

Lean 4.19.0, five modules independently replayed. All 19 named probes report no axiom dependencies.

- `VectorLinearReadout1030`: agreement of completed vector families is equivalent to agreement after every rational linear readout. For a smooth checked rational polygon, a cofinal witness with a supplied stable vector family transports both strict cut tests through **any** rational linear projection, without choosing a scalar limit, an invariant grid direction, or a new pairing. This does not provide a convergence theorem for unchecked paths.
- `SeamRefinement` proves arbitrary finite sequences of strict leaf splits within the same primitive and tree rotations preserve the literal sparse seam ledger, the Boolean verdict for every submitted ledger, and all corrected readouts. `SeamDenoRecode` separately proves rational-value equality of corrected readings for independently recoded split leaves; it does not assert literal denominator equality for those leaves. Both are finite algebraic results and do not assume smoothness.
- `LedgerPaddingOrder` computes signed readout order for actual boards. Within a genuinely linked component, each outcome has the expected signed route witness, and replacing either endpoint by a zero-equivalent board preserves the result. A signed order comparison alone does not construct a route.
- `SpikeCutoffWeightedBellman` gives a globally sound lower-table certificate for threshold decision trees with arbitrary nonnegative integer candidate weights, including zeros. A correct tree attaining the certified bound is weighted-optimal over all heights, including padded competitors. This is an optimality verifier, not yet a finite dynamic program constructing the lower table and attaining tree. Rational weights have not been formalized here.

See the [deductive analysis proof index](DEDUCTIVE-ANALYSIS-INDEX.md).
