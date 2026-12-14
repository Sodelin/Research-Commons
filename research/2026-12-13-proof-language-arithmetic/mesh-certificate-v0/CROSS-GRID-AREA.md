# Comparing disk meshes without a given disk area

Previous work: [boundary-area and volume](BOUNDARY-AREA-AND-VOLUME.md).

For each grid, let the inner and outer polygon readings be lower and upper bounds. Also record an interval for the radius–perimeter reading with endpoints no smaller than the inner area reading, in common units of doubled area. Comparisons are in a shared positive measurement stock.

The earlier comparison took a common disk-area value as a witness. The new comparison needs only the two directed inequalities: each inner reading must be at most the other grid's outer reading. In either direction, the perimeter difference is bounded above by the outer-minus-inner gap on the other grid and the excess of this grid's upper perimeter reading over its own inner area. The proof is to pass through the two inner readings, then spend only the other grid's outward gap. A separate mixed estimate compares area directly against perimeter. Zero gap on each grid alone is insufficient: disjoint singleton bands give a counterexample.

This is a finite theorem for any pair of admitted grids, not a claim that arbitrary polygons admit the comparison. For cyclic inscribed and enclosing polygons, the remaining geometric bridge is monotonicity under cross containment of the polygonal regions, followed by arbitrarily fine admissible grids, control of measurement rounding, and identification with completed Euclidean area and circumference. No completed area, definition of pi, or analytic integral is an input to the finite theorem.

Native stock Lean 4.19.0 exited zero. The two comparison theorems print `[propext, Quot.sound]`, and the counterexample prints no axioms. Source SHA-256: `833d178fa9d3acbf9b75c7c172b78acabd403fc81ef175dc68b63561917bc5d2`.
