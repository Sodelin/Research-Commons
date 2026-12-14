# Perplex / split-complex numbers

Unlike the Gaussian unit i, the split-complex unit j has square +1. In the unsigned switch language j just swaps coordinates, so applying it twice returns the input. The same swap commutes with reading the two signed port pairs. The separate integer-coordinate adapter checks multiplication by j, the nonzero zero divisors (1+j) and (1−j), and the multiplicative quadratic norm a²−b².

The light-coordinate map (a,b) ↦ (a+b,a−b) is injective over integer coefficients, and makes multiplication componentwise. Its integer image is not asserted to be all integer pairs. Over real coefficients, adding and subtracting these coordinates and dividing by 2 gives the inverse. Along these coordinates multiplication by j leaves one component and flips the other. This explains the difference from the quarter-turn operator i, and the hyperbolic rather than circular geometry of the norm.

The function theory is called **split-complex**, **hyperbolic**, or **para-complex analysis**. It is analogous to ordinary complex analysis but not identical: its real algebra has zero divisors, and the null directions change the function theory. A primary example is [Libine's hyperbolic Cauchy integral formula](https://arxiv.org/abs/0712.0375). This artifact checks the algebra and coordinate transport, not the analytic theorem.

Stock Lean 4.19.0, joint package 34 steps, exit 0. Perplex.lean SHA-256 7446a88e44ccfe5a31459e1294fb38e50ce672e63869a4906a68e2635cb08b35. Structural swap and zero-divisor checks have no named axioms; the numerical adapters report propext and Quot.sound. No Choice or sorry.
