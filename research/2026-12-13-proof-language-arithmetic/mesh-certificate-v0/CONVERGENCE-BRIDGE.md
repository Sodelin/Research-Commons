# From finite meshes to convergence

Status: hand proof of a general rational mesh estimate and two local calculus bridges. This note does not report a new Lean check. It uses rational arithmetic and ordered refinement. It neither assumes an integral nor derives arithmetic from logic alone.

## Inputs

Take a closed rational interval of positive length and a rational-valued height sampler. Supply a uniform continuity rule: for every positive rational height allowance, it returns a positive rational width cap, with proof that any two rational sample points within that cap have heights differing by at most the allowance. The uniform rule is an input, not a consequence of how points are encoded. The zero-length interval has zero total.

## Compare independently chosen partitions

Divide the requested total allowance by twice the interval length. Ask the continuity rule for a width cap at that height allowance.

Take any two tagged partitions within that cap. Merge their cut points. On each new piece, use the left endpoint as a common sample. Pass each original cell's old height to all the pieces it contains. Splitting the width does not change the total for that old height, by distributivity. The common sample and the old tag both lie inside the original cell. Replacing the old height therefore costs at most the height allowance scaled by the piece's width. The piece widths join to the interval length, so each old total is within half the total allowance of the common total. The two old totals are within the requested allowance of each other. The tags need not match, and refinement by itself does not preserve the sampled total.

## Produce a name instead of assuming a limit

Request allowances by repeated halving. Retain the smallest width cap seen so far. For each cap, repeatedly halve the mesh widths until the mesh fits, and take its exact rational total. Termination uses the Archimedean property of rational scales. Any two totals from that stage onward meet its allowance. Every other sequence of tagged partitions whose widths tend to zero has the same eventual agreement with this name. This gives a rational Cauchy name with an explicit error rule, not necessarily a rational limit. Treating names as real values requires an interpretation that identifies names with vanishing discrepancy and respects arithmetic and order. No theorem that every Cauchy sequence already converges in a preexisting real field was used to produce this name.

## Pass the result to calculus

* **From accumulation to slope.** Define accumulation through the mesh names. Splitting at a rational cut is additive: concatenate fine partitions from either side and use partition independence for the whole interval. Near a point, continuity makes every sampled height on the short interval close to the height at the point. Scale the allowance by the interval width and pass the bound to the accumulation name. Dividing the change in accumulation by the width leaves just the height allowance. For steps to the left, use the oriented change. This gives the slope estimate for rational steps; an extension to all real steps needs the real-domain interpretation.
* **From slope to accumulated change.** Suppose an endpoint value assignment comes with a uniform local increment bound: on a sufficiently short rational cell, its change is within the height allowance scaled by the width of what its left-end slope predicts. Join the changes and cancel intermediate endpoints. The errors are bounded in total by the allowance scaled by the interval length. With the shared mesh theorem this identifies the accumulated slope with the endpoint change, as names. This assumes the uniform local increment bound. A derivation from ordinary pointwise differentiability, under the usual hypotheses, is not supplied here.

## Reuse in the checked family

[The existing tagged-mesh kernel](TAGGED-GRID.md) already supplies exact widths, in-cell tags, common rational encodings and specific estimates. [The irrational-name example](../irrational-name-v0/README.md) already supplies the other end: finite rational observations cohering across precision requests. The next Lean target is the common-refinement estimate on the existing mesh representation, then the adapter producing a name from a sampler and a proved modulus. The local polynomial examples should instantiate that route, not be duplicated. Keep the finite certificate checker separate from the constructive proof that arbitrarily fine certificates can be produced.
