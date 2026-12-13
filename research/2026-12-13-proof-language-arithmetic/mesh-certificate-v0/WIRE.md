# Mesh certificate v0

This is a portable certificate for the left-rectangle approximation of 2x on
[0,1]. It is a finite arithmetic contract, not a limit axiom. It intentionally
contains no floating-point values.

## Wire format

A single ASCII whitespace-separated record, in this order:

```
N E-num E-den Rect Def h1 h2 ... hk
```

Each token is an unsigned decimal integer. N, E-den, and all h_i must be
positive, and the width list must be nonempty. The epsilon numerator may be
zero. The widths represent h_i/N and must sum to N. A producer must supply the
two independent claims Rect and Def; the checker recomputes both. For prefix
position x_i equal to the sum of previous h's, the defining equations are

```
Rect = 2 * sum(x_i*h_i)
Def  = sum(h_i*h_i)
```

The exact normalized approximation is Rect/N² and its error is Def/N².
Acceptance of the requested tolerance is the comparison
`Def * E-den <= E-num * N * N`. Equality passes. Well-formed and correct data
outside tolerance is a valid certificate with a failing tolerance decision,
not fraud. A checker must distinguish an incorrect numeric claim from an
unmet tolerance. A finite-word evaluator may reject for overflow; it must
not wrap and accept. Lean's model uses unbounded naturals. An external text
parser does not inherit the correctness theorem for an already-decoded payload.

Examples:

| Record | Expected |
|---|---|
| `6 7 18 22 14 1 2 3` | valid; exact tolerance equality |
| `6 1 3 22 14 1 2 3` | valid; outside tolerance |
| `6 7 18 23 13 1 2 3` | invalid, even though Rect+Def=36 |
| `6 7 18 22 14 1 2 0 3` | invalid zero width |
| `6 7 18 22 14 1 2` | invalid partition |
| `6 7 0 22 14 1 2 3` | invalid tolerance denominator |

## Meaning of the proof

The exact increment identity is
`(x+h)^2 = x^2 + 2*x*h + h^2`. Therefore the finite trace closes to N²
independently of how wide each step is. Carrying the proof to the language
means defining the transitions on its own proof bodies, showing their
meaning agrees with this contract, and leaving normalization into real
numbers to a separate theorem. This is the same architecture as an
open-problem certificate: correct checking does not imply that a rule
produces a passing witness for every input.
