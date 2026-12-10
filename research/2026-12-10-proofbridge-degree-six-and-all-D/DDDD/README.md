# No weighted 6:7 switch with four five-fiber D views

Nolan Downard and Dot, December 10, 2026.

Let a signed atomic measure have six positive and seven negative centers in the plane, all thirteen centers distinct, with strictly positive absolute masses. Take any four distinct projection directions. A **D view** is a vanishing projection with exactly five occupied fibers, whose counts of positive and negative labels are
\[
2{:}1,\quad 1{:}2,\quad 1{:}2,\quad 1{:}1,\quad 1{:}1.
\]
All four views **cannot** be D. This does not require convex separation or integral masses. It does not exclude other mixed all-five profiles or general measurable competitors.

## Proof index

The signed count vector \(\delta\) groups labels by exact equality of their masses. Its positive count \(k=\sum\delta^+\) lies in \(1,2,3,4\): it cannot be zero because total signed label count is \(-1\) but total signed **mass** is zero, and the two equal-weight \(1{:}1\) fibers leave only four positive exceptions in each D view. The normalized tier first-moment map has rank at most two because a projection direction is a linear form on the plane.

- [Rank zero, all counts](all-five-DDDD-rank-zero-obstruction.md)
- Count one: [rank one](all-five-DDDD-rank-one-count-one-obstruction.md), [rank two](all-five-DDDD-rank-two-count-one-obstruction.md)
- Count two: [rank two](all-five-DDDD-rank-two-count-two-obstruction.md) with [rank-one addendum](all-five-DDDD-rank-one-count-two-addendum.md)
- Count three: [rank one](all-five-DDDD-rank-one-count-three-obstruction.md), [rank two](all-five-DDDD-rank-two-count-three-obstruction.md)
- [Count four, all ranks](all-five-DDDD-count-four-obstruction.md)

Proofs use weight-tier moments, anchored distinct-pair incidence, and the [split-plane grammar](https://github.com/Sodelin/Research-Commons/blob/c0d8102d578dc08b36f7c7931f3ed0f65bd8062a/research/2026-12-10-proofbridge-six-seven-five-fiber-and-lattice-bands/six-seven-one-six-split-grammar.md). See the [B/D reassociation argument](https://github.com/Sodelin/Research-Commons/blob/c0d8102d578dc08b36f7c7931f3ed0f65bd8062a/research/2026-12-10-proofbridge-six-seven-five-fiber-and-lattice-bands/six-seven-one-six-B-D-obstruction.md), [three-D role argument](https://github.com/Sodelin/Research-Commons/blob/c0d8102d578dc08b36f7c7931f3ed0f65bd8062a/research/2026-12-10-proofbridge-six-seven-five-fiber-and-lattice-bands/six-seven-one-six-three-D-obstruction.md), and [at-most-four splits in a plane](https://github.com/Sodelin/Research-Commons/blob/c8e4b4c5c3b0b0b8a5fd0cde640d2e4a56d80366/research/2026-12-10-proofbridge-no-D-obstructions-and-lattice-boundary/six-seven-all-B-obstruction.md).

The count-three branches use [one fixed-role exact screen](DDDD-same-plane-obstruction.md). The replay exhausts equality partitions and necessary incidences for three matching D role profiles plus a fourth with repeated ordinary roles. The eight remaining role inventories force two different masses each to be half the same heavy mass; hence none is valid. The screen does not assume the fourth view's moment is zero or impose the overall rank. Run it with \`node DDDD-same-plane-replay.js\`. It is an exact finite calculation of the stated branch, not Lean verification of the geometric proof.

Compare [the prior three-B exclusion](https://github.com/Sodelin/Research-Commons/blob/c03565fdc9accd827f4b31d33e3380b1d05a1809/research/2026-12-10-proofbridge-sharp-hexagons-BBBD-and-three-extra-band/README.md). For convex-separated weighted \(6{:}7\), earlier work requires at least one D view; the result here shows that an all-D solution is impossible, not that every other mixture is impossible.
