# Nonlinear inverse ranks and triple polynomial refinement

## Analysis

`BiModularChartInverse` replaces rank-preserving noncontraction with an existential finite inverse rank at each requested source rank. No globally chosen modulus function is supplied. Rational brackets, a represented forward map and inverse, both round trips, and strict order in both directions are checked. The forward geometry still has its explicit bound. `ZeroSquareBiModulus` and `ZeroSquareInverseSharp` verify why the change is strict: for squaring on [0,1], the optimal inverse rank is exactly j² at each positive integer rank j; a fixed linear factor cannot work across the interval. The represented inverse exists on the entire closed interval.

`ExpandingChartComposition1700` composes two expanding charts with the product of their forward rank bounds. The composite and sequential represented charts have the same two cuts. Two already checked substitutions compose via an integrable intermediate graph and require no new composite cell budget. `BiModularComposition1700` composes the existential inverse ranks and proves exact forward aliasing; embedding the older chart agrees with composition. `BiModularIntegral1700` extends order-free represented integral agreement to the wider chart class, including the inverse readout. Legal tags, source supply, and cofinal cell errors were not removed by the inverse theorem.

## Arithmetic

The three actual nonzero input reports refine to one shared pairwise-coprime factor roster with independent signed reconstruction of every input. On a common roster, min and max exponents distribute and yield actual stocked greatest/least certificates against any external row. For two live represented inputs, the actual total integer GCD and LCM compute those min/max powers scaled by the natural-number gcd/lcm of coefficient contents. The nested three-input integer distributivity wrapper, zero cases, and scalar distributivity are not claimed here.

The existing Mason checker has an acceptance-preserving richer output: each actual compact factor row contributes its degree once regardless of multiplicity. The support polynomial product is squarefree and its degree strictly exceeds each of the three input degrees for accepted triples. No factor roster or degree is supplied by the caller, and compact squarefree rows are not claimed to be irreducible.

Lean 4.19.0, commit `6caaee842e94`. Twelve independently rebuilt modules, all exit 0. Of 60 explicit probes, 40 have no listed axioms and 20 list only `propext`.
