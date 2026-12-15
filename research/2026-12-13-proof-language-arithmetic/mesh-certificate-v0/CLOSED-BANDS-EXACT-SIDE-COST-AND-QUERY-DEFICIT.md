# Closed bands, exact side costs, and query deficit

Lean 4.19.0 checkpoint, 2026-12-15 02:25 UTC. Five independently compiled source modules and 37 audited declarations with no reported axiom dependencies. This does not audit every declaration in the full corpus.

- [Closed bands](SpikeStripClosed.lean): weak closed contact and arbitrarily small total cost suffice for the band comparison; the common interior buffer follows from strict slack by finite enlargement. Zero-width bands are allowed in the input. The reverse theorem keeps the local secant and rich tag premises.
- [Strict example](SpikeNeedles.lean): a zero baseline with additional unit-height readings at every reciprocal site has arbitrarily cheap closed covers. A finite prefix uses singletons and the tail one short band. No listed, fading-height certificate can give the same comparison to the zero baseline. This does not exclude representations using a different comparison graph.
- [Approximation streams](SpikeTape.lean) and [finite scan](SpikeScan.lean): for interior centers with an explicitly supplied rational tape satisfying a checked error bound, universal left-derivative existence for the binary step is equivalent to the limited principle of omniscience for streams carrying computational decisions. Finite prefixes of hit flags construct the tape for the converse. There is no conversion from merely propositional decisions to computational data and no claim for arbitrary represented centers without tapes.
- [Query deficit](PowerDeficit.lean): for a correct depth-bounded tree, every unit missing from the cap is accounted for by shape holes, repeated coordinate occurrences, or excess distinct queries over the fixed lower bound. One below the cap gives exactly the three structural alternatives. Excess cardinality does not imply that one individual coordinate can be dropped.

[Independent Lean replay](CLOSED-BANDS-EXACT-SIDE-COST-AND-QUERY-DEFICIT-REPLAY.txt).
