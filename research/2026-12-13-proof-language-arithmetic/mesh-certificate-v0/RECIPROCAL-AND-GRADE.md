# Infinitesimal and infinite readings are reciprocal

ReciprocalCore.lean imports Init and uses an arbitrary relation and an order-reversing involution at the given probes. It proves the general equivalence without assuming a field or an arithmetic operator.

GradedReciprocal.lean instantiates it in the positive monomial fragment. A value has a positive rational coefficient recorded as a numerator and denominator, and an integer degree. Compare degrees in reverse first, then compare coefficients only within one degree. Inversion swaps the coefficient entries and reverses degree; its order reversal is proved, and multiplication by the inverse gives the unit up to equivalent representation. A unit-coefficient degree-one element lies below every degree-zero element with positive coefficient; its inverse lies above every such element. Specializing to positive integer probes gives the infinitesimal and infinite pair. Both are members of the extended structure; neither is an added universal infinity or a cardinality statement. The positive monomial fragment is not the full field of rational functions. No limit or real completion is involved in the proof.

Lean 4.19.0 6caaee842e94, exit zero, all seven printed theorems have no axiom dependencies. Source hashes: ReciprocalCore.lean 88b735b5d38e6ac25b70d57d92e498f3032b1ee95234bbe6fafbcf012c46aebd; GradedReciprocal.lean 480de92cbddf5ecf21b1acf1b8c26f779351c000d7afc9180eef2ca0665c3cb4.

For the ordinary analysis route, do not switch the target to this extended order. The useful next obligation is to construct genuinely narrow rational brackets from specified continuity data and prove their agreement with the real integral. That requires precision witnesses and compatibility under subdivision, not nonzero infinitesimals.
