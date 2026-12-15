# Exact divisibility and nonlinear mesh budgets

## Arithmetic: exact quotient witnesses and what stock can hide

- `MasonTraceDivisibility1630` decides stocked divisibility by comparing the two exponents on each nonunit row of the actual common refinement. The witness uses the exponent differences. A literal unit row `[1]` contributes no constraint.
- `MasonActualMeetJoin1630` computes canonical entries for the pointwise minimum and maximum exponents. The compact checker returns those actual entries, and their recombined product equals the original product coefficient by coefficient.
- `MasonCanonicalMeetJoinDivides1635` supplies all four quotient witnesses: the minimum view divides each input, and each input divides the maximum view. All four have stock 1 for the normalized tagged products, so these are integer polynomial quotients, not merely divisibility after scaling.
- `MasonWeightAntisymmetry1635` proves that mutual stocked divisibility on one shared compact pairwise-coprime roster is exactly equality of the visible exponents, and implies equality of all coefficients. The neutral unit slots can differ.
- `MasonIntegralBoundary1635` treats nonzero raw divisors. Literal integer divisibility is equivalent to stocked divisibility plus divisibility between the integer gcds of the two coefficient lists. It constructs the integer quotient by cancelling the supplied stock coefficient by coefficient. The fixture `2(1+x)` stock-divides `1+x` but does not divide it integrally.

The four bounds and exact recombination do not yet identify the canonical min/max reports by a universal property against all external polynomials.

## Analysis: separate mesh geometry from legal tags

`CubeWindowGeometry` uses the exact cubic secant factor `x²+xy+y²` on rational windows inside [1,2]. Cubing strictly preserves order, maps each window to its actual cubic image, and transforms source rank 12j into target rank j. This is a geometry and fineness certificate: it does not supply legal preimages or by itself prove cubic substitution.

`MasonContentDivisibilities1635` brings the four exact quotient directions back to actual raw inputs: the normalized minimum divides both raw inputs, and scaling the normalized maximum by a common multiple of the two signed contents makes it an integral multiple of both. The product of the signed contents provides one explicit such scale; minimality is not claimed.

`MonotoneMeshBudget` factors out the transport argument: an increasing rational map with a rank bound sends actual finite source meshes to actual target meshes once mapped tags are legal. If the cell errors are bounded by a common small budget times each cell width, telescoping yields an interval-wide error bound. At cofinally fine ranks, this gives exact integral agreement from source mesh supply and target integration. The cube instantiates the rank geometry only; the cube-specific cell errors and legal preimage supply remain separate obligations.

## Replay

Lean 4.19.0, commit `6caaee842e94`. All eight source modules compiled with exit 0. Across 32 explicit probes: 18 have no listed axioms and 14 list only `propext`. This characterizes these checked declarations, not the whole project. No universal external-polynomial lattice property or general fundamental theorem of calculus is asserted.
