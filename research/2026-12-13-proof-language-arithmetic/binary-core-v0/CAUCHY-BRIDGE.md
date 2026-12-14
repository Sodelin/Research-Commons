# An exact algebraic bridge toward the split Cauchy formula

For ordinary complex holomorphic f, on a closed positively oriented circle in a holomorphic neighborhood of its closed interior, integrating f(z)/(z−z₀) gives 2πi f(z₀) for an interior z₀. One can deform the circle to a small loop about z₀ and isolate the value at the center. At the center of a circle the formula is a boundary average. See [ordinary Cauchy formula notes](https://math.iisc.ac.in/~vvdatar/courses/CA_Lectures.pdf#page=58).

In the split plane the shifted reciprocal can degenerate on two null lines. [Libine's split-complex integral formula](https://arxiv.org/pdf/0712.0375), Proposition 7, treats smooth bounded split-holomorphic data near a region bounded by norm hyperbolas. It uses a regularized kernel and improper boundary integration; simply replacing i by j in the ordinary formula is not valid.

## What the Lean code checks

Supply two first-derivative values as input data; no assertion that a function has those derivatives is made. The equation D_y = j D_x is equivalent to the two zero cross-channel observations: along direction (1,1) the minus channel vanishes, and along direction (1,−1) the plus channel vanishes. An exact integer jet satisfies this criterion but not the quarter-turn criterion. Separately, zero split norm is equivalent to lying on one of the two null lines, where an inverse cannot exist even in this integer coefficient model.

What to add next: a coordinate chain rule over real coefficient functions, justify differentiation along the null lines, and then selective contour and regularization lemmas with exact differentiability and boundary hypotheses. The kernel packet does not prove any real derivatives, contour convergence, or either integral formula.

Stock Lean 4.19.0, joint package 35 steps, exit 0. SHA-256 f3483ce7a9324d631f17126748b044a5fa015c82cdea5c854b40138e064a1e32. All four prints at most propext and Quot.sound, no Choice/sorry.
