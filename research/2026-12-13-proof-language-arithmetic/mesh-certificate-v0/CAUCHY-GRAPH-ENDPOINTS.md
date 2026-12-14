# Cauchy graph transport and moving endpoints

A Lipschitz graph preserves Cauchy input names without sampling them on a prescribed schedule. Readings arbitrarily late in the input name are enough for existence; any two lifted outputs for equivalent input names give the same lower and upper rational cuts. This does not assert that every partial graph has such readings.

For the accumulation problem, shifting either rational endpoint changes the cut by an amount bounded by the density bounds times the width of the strip swept by that endpoint. Both endpoints can move, with separate signed bounds on their strips. These exact transfer rules use supplied pieces and Cauchy control on the whole window, and require no global Lipschitz condition. They do not yet show that a family over independently moving endpoints is Cauchy.

Bounded point evaluation alone need not extend: two rational Pell names describe the same input cut on opposite sides of the square-root-of-two boundary, but the threshold graph reads zero on one side and one on the other. This rules out an extension preserving Cauchy names for that graph, not arbitrary discontinuous definitions at real points.

Stock Lean 4.19.0: graph transport and endpoint cut-motion probes all report no axioms. The Pell audit main statements report `propext` and `Quot.sound`, not Choice or `sorryAx`.

Replay: [NamedGraph.lean](NamedGraph.lean), [EndpointMotion.lean](EndpointMotion.lean), [PellAudit.lean](PellAudit.lean).
