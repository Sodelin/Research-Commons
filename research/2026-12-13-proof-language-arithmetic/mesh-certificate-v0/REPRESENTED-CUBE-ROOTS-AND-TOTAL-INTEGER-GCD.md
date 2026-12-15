# Represented cube roots, the rational-tag obstruction, and integer GCD

## Analysis

`RepresentedCubePoint`, `RepresentedCubeEdges`, and `RepresentedCubeRoot` construct an order isomorphism of the represented intervals [1,2] and [1,8]. The inverse uses finite rational brackets at every rank. The round trips, equality and strict-order reflection, and uniqueness are Lean checked. `LocalCubeSubstitution` uses this actual map and inverse for exact ordinary substitution with directed represented endpoints, without choosing their orientation. Legal rational cube preimages are required only on the rational subwindow that contains the source endpoints; existence of a represented inverse is not a replacement for that requirement.

`RationalPowerTagObstruction1645` establishes an exact boundary: a tag has neither a square nor any higher integer-power rational preimage if its value is twice an odd numerator divided by an odd denominator. The proof works for unreduced rational inputs. Those tags form a dense set on the target interval [1,8]; the constant-one target integrates, but its rational-tag cube pullback admits no source mesh on [1,2]. The statement concerns the graph's legal rational tags, not a failure of ordinary substitution for the standard constant function. `RepresentedCubeRootTwo1645` constructs the represented cube root of 2 and proves it has no rational alias.

## Arithmetic

`MasonIntegralCanonicalGcd1645` computes the canonical primitive minimum-exponent shape and scales it by the integer GCD of the two actual coefficient contents. For two accepted nonzero inputs it divides both with integer quotient witnesses, and every external integer common divisor divides it. The external divisor is not assumed live separately; that is forced by its relation to a nonzero input.

`MasonIntegralGcdTotal1645` makes the integer GCD unconditional over arbitrary coefficient lists. Two zero-valued lists return zero; with one zero list the answer is the sign-normalized associate of the survivor. This preserves the coefficients, allowing trailing zero aliases, and does not assert a literal trimming pass.

`MasonActualCanonicalLcm1645` closes the previous degree-witness obligation automatically for two accepted inputs. The exact canonical maximum-exponent product has the stocked LCM property against all external stocked common multiples, with no supplied degree or factorization. It is proportional by explicit nonzero stocks to the independently computed raw Euclidean LCM. This canonical join alone is not an integer LCM until the correct scalar content is attached; the previously checked Euclidean integer LCM does attach that content.

## Replay

Lean 4.19.0, commit `6caaee842e94`. Nine source modules compiled with exit 0. Among 54 explicit probes, 34 have no listed axioms and 20 list only `propext`. This is the dependency profile of these declarations, not all project declarations.
