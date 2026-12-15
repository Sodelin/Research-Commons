# Rational tests determine represented interval integrals

December 15, 2026, 11:00 UTC pass.

- [RationalDeterminesRepresented1100.lean](RationalDeterminesRepresented1100.lean): for two integrable graphs, their ordinary integral tests on all strict rational subintervals agree if and only if their represented interval readouts agree everywhere in the ambient span. With one graph already integrable, the other need only supply its ordinary readouts; rational agreement forces its integrability. No pointwise graph equality or chosen value at an irrational endpoint is needed.
- [IntrinsicNamedAddition.lean](IntrinsicNamedAddition.lean): ordinary integrability of one graph supplies rational additivity for independent exact local names. Completed left and right names compose directly to the actual integral of the whole, without supplying a whole-interval name or an extra additivity hypothesis. Three graphs can use this law when linked through rational interval agreement to the common graph.
- [LedgerMovingCompose.lean](LedgerMovingCompose.lean): moving signed corrections compose through an identical actual middle board. Independent uniform late cutoffs suffice; neither correction must converge separately. For agreement of the adjusted outer cuts, the left family must also be supplied and Cauchy.
- [SpikeCutoffBackRows.lean](SpikeCutoffBackRows.lean): build materialized rows of optimal costs and first optimal split pointers together. The costs are exactly the previously verified table, and the pointer agrees with its first minimizing split. [SpikeCutoffDirectRebuild.lean](SpikeCutoffDirectRebuild.lean) then reconstructs directly from those pointers without re-scoring candidates, yielding the unchanged globally optimal tree. No asymptotic efficiency claim.

Replayed in Lean 4.19.0 with all 20 named probes axiom-free. This result does not produce integrability from an arbitrary graph with no readout supply or agreement evidence.
