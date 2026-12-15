# Exact local cube substitution and universal stocked divisibility

## Analysis

For the rational-tag graph language on a strict subwindow ([a,b]subseteq[1,2]), `CubeTagIntegration.local_iff` assumes target integrability on ([1,8]). The cubically transformed graph, whose values at (t) are weighted by (3t^2), integrates on ([a,b]) exactly when legal rational cubed tags are dense there. When they are, the integral agrees with the target integral over ([a^3,b^3]). There is no separate amplitude premise: it follows from target integrability.

- `CubicCellBudget` factors the exact cubic secant and proves that the discrepancy on each tagged cell is at most (12B) times its width squared for bounded signed target values. A source rank of (12Bm+1) suffices for a cell budget of width divided by (m).
- `CubeRankSharp1640` verifies a separate sharp statement: 12 is the smallest integer multiplier for **rank transport** on the full window ([1,2]). The certificate (x=45/23, y=2, j=2) rules out rank multiplier 11 and all smaller ones. This is not an optimality claim about the error constant.

## Arithmetic

- `MasonStockLcm1640` proves the actual Euclidean row is a stocked common multiple and divides **any** external stocked common multiple. The external multiple need not have a particular factor representation. A common factor and coprime complementary cofactors let the proof cancel that factor, pack the two coprime quotient divisibilities, and reattach it.
- `MasonStockLcmTotal1640` removes the liveness assumption. In the zero branch an actual common multiple has every coefficient zero, so a zero quotient provides the required certificate; the algorithm uses the executable degree scan.
- `MasonOverlapExcess1640` proves that, on the computed shared factor roster, each side is the minimum-exponent product times its excess, and the maximum-exponent product is the minimum times both excesses. The two excess polynomials come with a scalar Bézout certificate.

- `MasonCanonicalGcd1640` proves the greatestness of the minimum-exponent report against arbitrary external stocked common divisors of accepted raw inputs. Together with the earlier exact common-divisor witnesses, this gives the stocked GCD universal property.
- `MasonIntegralLcm1640` treats two nonzero integer polynomials. The algorithm scales the positive primitive Euclidean LCM shape by the ordinary LCM of the two coefficient contents. Its least property is in literal integer divisibility, with integer quotient witnesses. For example, the LCM of (2(1+x)) and (3(1+x)) is (6(1+x)), not just (1+x).

Neither stocked divisibility nor polynomial certificates alone prove a result for unrestricted real integration. The cube result explicitly retains the legal-tag support criterion.

The canonical join also has an axiom-free bridge from the checked coprime shares and an explicit degree witness for the meet to any external stocked common multiple (`MasonCanonicalLcm.least_from_shares`). A one-step adapter that obtains that witness and transports the raw inputs automatically is not included here.

## Replay

Lean 4.19.0, commit `6caaee842e94`. Nine modules compiled with exit 0. Of 34 explicit probes, 23 have no listed axioms and 11 list only `propext`. The dependency count covers these declarations only.
