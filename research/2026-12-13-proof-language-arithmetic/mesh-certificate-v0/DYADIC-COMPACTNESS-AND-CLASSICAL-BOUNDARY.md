# Dyadic compactness and the classical boundary

For an original rational quotient on a nondegenerate rational window, Lean now proves that pointwise positive apartness at every centered name is equivalent to existence of a finite pruned certificate, classically. No separate finite-cover premise is needed on this route. The theorem does not replace pointwise apartness by mere negation of equality, and does not give a computable certificate depth from those logical hypotheses alone.

If a rational window had no finite cover, repeatedly retain its left half unless the left already has a finite cover, in which case retain the right. This builds a shrinking branch of uncovered cells. The supplied branch generates a centered Cauchy name by relating each depth to all rationals in that cell; no selector, function of sample points, or choice is used in this construction. A ball about the limit captures a sufficiently late whole cell, contradicting the branch. For arbitrary ball centers the generic cover uses membership at the tighter tolerance Close(2*m) and coverage at Close(m), not mere eventual closeness at precisely the boundary threshold. A self-centered route avoids that issue by using each name's own local ball.

- [Midpoint split and finite cover merging](NamedCoverMidpoint2155.lean)
- [Bad branches and the exact decision boundary](BisectionBadPath2155.lean)
- [A named ball captures a whole sufficiently narrow cell](BernsteinBallCapture2155.lean)
- [A supplied dyadic branch is a centered name](BernsteinDyadicCenter2155.lean)
- [Tighter admission and choice-free route given decisions or a binary bar principle](NamedTightCover2155.lean)
- [Self-centered finite cover and ordinary FTC](BernsteinClassicalCompact2155.lean)
- [Exact classical criterion for the original pruned checker](NamedClassicalGuard2155.lean)

Lean 4.19 independently replayed all seven modules with exit 0. Supplied branch and finite decision path lemmas need no axioms. The implications conditional on the binary bar or a relevant decision procedure use propext and Quot.sound. The unrestricted classical theorem additionally uses Classical.choice via Classical.propDecidable, not through a choice of rational samples. There is no claim of constructive elimination of this residual decision.
