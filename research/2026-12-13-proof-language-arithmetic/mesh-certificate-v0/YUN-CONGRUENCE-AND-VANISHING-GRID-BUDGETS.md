# Yun congruence and vanishing grid budgets

**2026-12-15 14:25 UTC.** Independent Lean 4.19.0 replay exited 0; all 15 named axiom probes are clean.

- [Raw Yun identity](MasonYunDelta1420.lean) with exact [stock-divisor congruence](MasonYunCongruence1425.lean): under the live-source condition, among stock divisors of the first cofactor Q, dividing G times Q′ is equivalent to dividing G. The two actual GCD scans consequently have equal degree. This gives the first transfer from any common divisor of Q and Q′ to a divisor of G, but not unconditional squarefreeness.
- [Finite power obstruction](MasonYunNoPowerTower1425.lean): a positive-degree D cannot divide a nonzero G of degree g to power g+1, even with a nonzero integer stock. A power-escalation theorem that reaches this cutoff would close the remaining raw quotient squarefreeness route; that theorem is not assumed.
- [Vanishing total grid budgets](VanishingGridBudgets.lean): arbitrary finite grid trees with nonnegative local errors may replace exact leaf equality. Prefixes use at most the aggregate error, and the existence of arbitrarily fine grids with arbitrarily small **total** error gives exact agreement of the represented ordinary integrals. No nesting is required. Pointwise small cell errors alone do not give the total bound; no unrestricted real FTC is claimed.

```text
aeff2a3caa4557cf3678f89d85780a20ec95bf835a8f726a3eb7cf24611e1b16  MasonYunDelta1420.lean
7a85ce6059df266f55c481f86466413caee7167c4e79b8454b2c12fa8fdc5863  MasonYunCongruence1425.lean
f1e705d5fefc2349ddfcca5fd6621a504ec6021c5d610528aa0c44a4875e8b45  MasonYunNoPowerTower1425.lean
0562b086d13725c4a3c08766db0a47d6729ce2a8f7bd6fd607768c2beb748f5b  VanishingGridBudgets.lean
```
