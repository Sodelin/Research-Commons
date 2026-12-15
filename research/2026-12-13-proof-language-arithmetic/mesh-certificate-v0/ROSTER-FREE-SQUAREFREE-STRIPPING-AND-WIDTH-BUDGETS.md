# Roster-free squarefree stripping and width budgets

**2026-12-15 14:30 UTC.** Independent Lean 4.19.0 replay exited 0; all 25 named axiom probes are clean.

- [Raw derivative quotient](MasonYunRawSquarefree1430.lean): for every live integer coefficient row P, the actual stocked quotient by its computed derivative GCD is squarefree, with no factor roster. Every quotient emitted by any checked stripping trace is therefore squarefree, also without a roster. The integer stocks are nonzero and need not be units.
- The proof constructs [coprimality with the residual](MasonYunObstruction1425.lean), uses [differentiated stocked equations](MasonYunPower1430.lean) for the power step, and [cancels the residual](MasonYunPowerTransport1430.lean) by stock Bézout transfer. [The closure](MasonYunClose1430.lean) reaches an explicit finite degree cutoff. If a positive-degree row divided both Q and Q′, its power of degree-cutoff-plus-one would divide the live GCD and violate degree bounds. This does not factor into irreducibles, prove integer abc, or claim novelty for the standard characteristic-zero squarefreeness result.
- [Width-weighted grid budgets](LengthWeightedGrid.lean): locally different error certificates bounded by the local width times one nonnegative tolerance accumulate to a width-weighted total independent of the number of cells. Cofinal fine grids with vanishing width-weighted tolerances recover exact represented directed integral agreement. The calculus interface and its integrability premises are unchanged.

```text
8c168d8f52d3dd3a7dcedf947d11ef07b5ddf72c312fe8035c050ccb012df54f  MasonYunObstruction1425.lean
eda37b25f7dc6e5f014e3d471b1f83b29a6dbd637b58cd5e7e318e875ec515c4  MasonYunClose1430.lean
584bb581fd073b2ae5615fa3508e743249a006da793ad0463f8e3be374dfe12d  MasonYunPowerTransport1430.lean
7d51b8e1f78932c5ac24e593dcbdcf79de8a18b6fe978326990012883c21009d  MasonYunPower1430.lean
6c3d3169ed6f4c888533ef17790ff6985406b6114dc9fb03cc0d91afcea8ac67  MasonYunRawSquarefree1430.lean
854d4bcd4ba2ec7337a75e8296f0a607fddc39d9e5ba68dc637d190790335f49  LengthWeightedGrid.lean
```
