# Weighted \(6{:}7\): all three-D and all two-D profiles

We use the prior five-fiber grammar for signed atomic projections on six positive and seven negative distinct centers, each absolute mass positive. Measurements are four distinct directions. Every occupied fiber is balanced in mass, but it may contain different numbers of positive and negative labels. The same positive or negative pair of distinct centers cannot share a fiber in two distinct measured directions.

| Type | Positive : negative fiber counts |
|---|---|
| A | \(2{:}3\) and four \(1{:}1\) |
| B | \(2{:}2,\ 1{:}2\) and three \(1{:}1\) |
| C | \(1{:}3,\ 2{:}1\) and three \(1{:}1\) |
| D | \(2{:}1,\ 1{:}2,\ 1{:}2\) and two \(1{:}1\) |

The letters refer to the multiset of the four view types. All exclusions are for the stated profiles on arbitrary real planar menus, without convex separation.

- **Exactly three D:** [ADDD](ADDD-obstruction.md) at all tier counts, and **BDDD/CDDD** at [count one](BDDD-CDDD-count-one-obstruction.md), [count two](BDDD-CDDD-count-two-obstruction.md), and [count three](BDDD-CDDD-count-three-obstruction.md). Earlier work excluded [DDDD](https://github.com/Sodelin/Research-Commons/blob/92781365c038833c54705f27ee6bae31dfbe0a6b/research/2026-12-10-proofbridge-degree-six-and-all-D/DDDD/README.md).
- **Exactly two D:** [ABDD and ACDD](ABDD-ACDD-obstruction.md), [CCDD](CCDD-obstruction.md), and BCDD at [count one](BCDD-count-one-obstruction.md) and [counts two and three](BBDD-BCDD-large-count-filters.md). BBDD is excluded at [count one](BBDD-count-one-obstruction.md), [count two](BBDD-BCDD-large-count-filters.md), and [count three](BBDD-count-three-obstruction.md). AADD was already excluded by the [at-most-one A-or-six theorem](https://github.com/Sodelin/Research-Commons/blob/842e145cb1dcfc0134db433a6a050cb2529edcfb/research/2026-12-10-proofbridge-six-seven-endpoints-and-midpoint-cycles/six-seven-at-most-one-exception-cofiber.md).

Here the positive tier-surplus count is the number of excess positive labels after canceling equal weights, not the excess in total mass. It is at least one; an A view bounds it by two and a B or C view bounds it by three. This is why the listed count cases exhaust each full excluded profile.

Dependencies for the virtual ordinary-view argument: [split grammar](https://github.com/Sodelin/Research-Commons/blob/c0d8102d578dc08b36f7c7931f3ed0f65bd8062a/research/2026-12-10-proofbridge-six-seven-five-fiber-and-lattice-bands/six-seven-one-six-split-grammar.md), [three D](https://github.com/Sodelin/Research-Commons/blob/c0d8102d578dc08b36f7c7931f3ed0f65bd8062a/research/2026-12-10-proofbridge-six-seven-five-fiber-and-lattice-bands/six-seven-one-six-three-D-obstruction.md), [B/D](https://github.com/Sodelin/Research-Commons/blob/c0d8102d578dc08b36f7c7931f3ed0f65bd8062a/research/2026-12-10-proofbridge-six-seven-five-fiber-and-lattice-bands/six-seven-one-six-B-D-obstruction.md), and [C/D](https://github.com/Sodelin/Research-Commons/blob/c0d8102d578dc08b36f7c7931f3ed0f65bd8062a/research/2026-12-10-proofbridge-six-seven-five-fiber-and-lattice-bands/six-seven-one-six-C-D-obstruction.md). The transfer uses cofiber equalities, pair nonrecurrence, and the anchored linear moments of the grouped ordinary view; it does not require the virtual subgroups to occupy different geometric fibers. The [split-plane proof](https://github.com/Sodelin/Research-Commons/blob/c8e4b4c5c3b0b0b8a5fd0cde640d2e4a56d80366/research/2026-12-10-proofbridge-no-D-obstructions-and-lattice-boundary/six-seven-all-B-obstruction.md) supplies the four-split configuration facts.

These are independently audited hand proofs, not new exhaustive censuses or full Lean formalizations. Exactly-one-D profiles are not classified by this packet. Taken with earlier all-D and no-D exclusions, any remaining five-fiber weighted profile must have exactly one D. No conclusion for arbitrary measurable competitors follows.
