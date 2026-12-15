# Certified isolation of completed polynomial roots

A sign-changing bracket establishes existence, not uniqueness. Lean checked a strict sign-changing bracket containing three distinct completed roots, exactly 1/4, 1/2 and 3/4. Tracking one of them is not a census.

There are now two independent sufficient uniqueness criteria for arbitrary raw rows: strict increase over rational points in the window, or an inverse separation bound allowing either orientation. The former uses two rational anchors between any hypothetical distinct named roots and needs no supplied slope rate. For quadratics, checking signed slope bounds at the two rational endpoints gives the second criterion on all rational arguments, even with unrelated denominators. Lean combines this with the earlier existence proof to isolate exactly one named root in each of [0,1/4] and [3/4,1] for 1−8x+8x².

Squarefree support preserves the **whole named zero predicate at each name**, in both directions. As a result uniqueness and isolation transfer even to repeated original roots, where the derivative of the original polynomial may vanish. This proof concerns the same name; it is stronger than remapping some witness of existence.

- [Named-root equivalence under squarefree support](SupportSameNamedRoots2225.lean)
- [Strict-increase and inverse-separation uniqueness](NamedRootIsolation2225.lean)
- [Isolation interface and transfer](NamedRootUniquenessInterface2225.lean)
- [Rational quadratic slope bounds](QuadraticSlope2225.lean)
- [Both certified isolated irrational roots](QuadraticIsolatedRoots2225.lean)
- [Counterexample to uniqueness from signs alone](ThreeRootsOneBracket2225.lean)

Lean 4.19 independently replayed all six files with exit 0. Main declarations use propext and Quot.sound, not Classical.choice or sorryAx. This is conditional isolation plus exact fixtures, not a general all-root census.
