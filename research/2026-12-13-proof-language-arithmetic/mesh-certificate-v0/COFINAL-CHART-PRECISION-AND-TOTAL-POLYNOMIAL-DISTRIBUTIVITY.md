# Substitution with independent finite precisions

The constructive increasing chart inverse no longer needs a fixed forward *or* inverse rank multiplier. For each requested finite rank there must be some adequate finite rank in the other coordinate. Lean constructs the represented forward and inverse points without taking a chosen function selecting these ranks. Both inverse laws and both strict-order equivalences are checked.

`CofinalMeshBudget1705` removes the same fixed forward multiplier from actual finite mesh pushforward and exact integral recovery. It asks only for one adequate source precision at each requested target precision. `CofinalBudgetComposition1705` proves two such geometries compose and transfers the exact readout through an admissible intermediate graph. `CofinalRelationalSupport1705` proves that local extendible-tag density is necessary and sufficient, with the local cell-error receipts and target integration retained. `CofinalChartIntegral1705` connects the new chart directly to represented, orientation-free integral agreement.

The new theorem does not guarantee a legal tag, an error estimate, a rate of numerical convergence, or a rational inverse value when the represented inverse is irrational.

The exact square-root rank example is tied to the actual represented inverse; compatibility identifies the newer and older constructions by both their cuts and their strict comparisons.

## Arithmetic

Both distributive laws now hold coefficient by coefficient for the actual total integer polynomial GCD and LCM compilers, on arbitrary raw lists and every output coefficient. The proof uses the actual common refinement on three nonzero inputs, applies exponent min/max on that refined roster, and attaches exact scalar contents. The natural-number scalar laws are proved with coprime cancellation, exact division, and absorption rather than prime factorization. Zero input cases use concrete zero receipts and the existing universal divisibility property. No shared factor inventory or numeric degree is supplied by the caller.

The result is equality of coefficients; lists differing only by trailing zero aliases need not be literally equal. A separate checked consequence identifies the equality of each side's coefficient content.

Lean 4.19.0, commit `6caaee842e94`. Twelve rebuilt modules exited 0. Among 59 explicit probes, 41 have no listed axioms and 18 list only `propext`.
