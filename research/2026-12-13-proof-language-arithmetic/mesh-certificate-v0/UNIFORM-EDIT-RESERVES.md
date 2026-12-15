# Uniform error certificates for optional edit unions

Deductive foundations project, Sodelin.

For arbitrary directed edit families on a partial ordinary-integrable reference, `VisibleDirectedHeight.exact` gives necessity and sufficiency: common bounds in both signed directions, and uniform vanishing widths in both superlevel families at each positive height. Only edits on the reference's actual tag support count. There is a zero option in the union; it need not be present in every individual input stage. No numerical enumeration or imposed clock on the stages is required by this criterion.

For sequences of optional layers, `OptionalLayerChecks.sufficient_by_layer` provides a different, usable sufficient certificate. Check each layer independently against the original reference, and supply a shrinking nonnegative reserve whose successive decreases cover the largest allowed pointwise errors on supported tags. Every finite tail fits the reserve, so current tagged sums can be replayed to any desired precision using the original reference cut. This does not install an infinite sum operation.

The concrete `ReciprocalReserveStack.dense_roster` replaces the earlier failing dense unit-edit example with heights one over the product of successive positive integers. The reserve is a reciprocal; its decrease matches the next edit exactly. At every rational site, the construction offers some positive edit in a layer while the union preserves the original integral. This is checked for any integrable reference on a strict rational window (only supported tag sites contribute).

`EventualMeshReplay` separately transports integrability and both strict cut tests from uniform exact late-readout matching; it does not require agreement pointwise. `SpikeLadderTranscript` and `SpikeLadderTranscriptExact` supply an executable, fully consumed finite log interpreter with no oracle argument, with soundness from endpoint/recorded-answer receipts and exact agreement with a generated log.

All eight modules independently replayed with Lean 4.19.0; all 37 probes reported no axiom dependencies. Mathematical premises and finite recursion are explicit. None of these statements establishes a complete analytical foundation or by itself proves the full fundamental theorem of calculus.
