# Expanding charts and total integer LCM

## Analysis

The inverse construction no longer depends on the square or cube formula. `ExpandingChartInverse` starts with an increasing rational map on a closed rational interval, a finite rank distortion bound, and a no-contraction separation certificate. It constructs arbitrary-resolution brackets, represented forward and inverse points, and both round trips. `ExpandingChartOrder` proves strict order in both directions; `ExpandingChartInstances` recovers the established square and cube names and roots, with semantic equality rather than literal identity of these constructions.

`ExpandingChartIntegral1650` combines this chart with cofinal local mesh-error and legal-tag witnesses, source mesh supply, and target integrability. Lean verifies exact integral transfer at strict represented endpoints or at roots of strictly ordered target endpoints. The generic result does not yet expose an order-free directed wrapper. The chart's inverse and strict order on represented points do not imply legal rational tags or mesh supply.

## Arithmetic

- `MasonIntegralLcmTotal1650` computes a literal integer LCM of arbitrary lists of integer coefficients. Either zero-valued input yields the empty zero row. For two nonzero inputs the existing normalized Euclidean LCM is used. The result is a common multiple and divides every external integer common multiple, with quotient witnesses.
- `MasonIntegralCanonicalLcm1650` gives the same universal property for the actual canonical overlap join scaled by the LCM of the two coefficient contents, for accepted nonzero inputs. `MasonIntegralLcmAgreement1650` proves exact equality of coefficients between this result and the independently computed normalized Euclidean result, not just proportionality.
- `MasonTotalLcmMeasures1650` and `MasonTotalGcdMeasures1650` identify the total outputs' coefficient contents and prove unconditional scalar-content conservation for the product of the GCD and LCM. `MasonIntegralProductLaw1650` proves the stronger coefficient identity for the two accepted nonzero inputs: after an explicit unit sign adjustment, the actual integer GCD times the actual canonical integer LCM gives the original product coefficient by coefficient.

Lean 4.19.0, commit `6caaee842e94`. Ten modules independently compiled with exit 0. The 52 explicit probes comprise 29 with no listed axioms and 23 listing only `propext`.
