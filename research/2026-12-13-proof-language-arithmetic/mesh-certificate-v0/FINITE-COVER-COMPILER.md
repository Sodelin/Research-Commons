# Compile a finite list of safe radii into tagged cells

Status: hand proof of an exact rational certificate compiler. No new Lean replay. This closes the finite assembly step in [the local-radius bridge](LOCAL-RADIUS-BOUNDARY.md), not the problem of finding a covering list from arbitrary pointwise input.

## Input

Supply rational endpoints in increasing order and a finite list of rational tags within that interval. At each tag supply a positive rational safe radius and a proof of the required local increment estimate. Work with the symmetric open neighborhood around the tag. Shrink the radii first if a specified maximum cell width is also needed, then test coverage with those smaller neighborhoods.

## Check coverage and keep a useful chain

Remove duplicate neighborhoods and those contained in another. This does not change the union. In order of left endpoint, the retained right endpoints strictly increase; otherwise a neighborhood would have been contained. The retained tags strictly increase too, because each tag is midway between its own endpoints.

Start with the neighborhood with farthest right endpoint among those containing the left boundary. If its right endpoint is strictly beyond the right boundary, stop. Otherwise choose the neighborhood with farthest right endpoint among those that begin strictly before the current right endpoint and extend strictly beyond it. Repeat. Each step moves forward in the finite list. If there is no start, the left endpoint is uncovered. If there is no extension, the current right endpoint is an uncovered rational point in the target interval. Merely touching at an endpoint does not count as overlap for open neighborhoods. Thus failure gives an exact witness, and success gives an overlapping chain covering both boundaries.

## Turn the chain into a tagged partition

Between each neighboring pair of tags, choose a rational cut inside both neighborhoods and strictly between the tags. Such a cut exists: the two neighborhoods overlap, their endpoint order matches the tag order, and each neighborhood contains its own tag. More explicitly, take the midpoint between the later of the second neighborhood's left endpoint and the first tag, and the earlier of the first neighborhood's right endpoint and the second tag. The two bounds are strictly ordered.

Consecutive cuts are in increasing order because each lies between its own two tags. Attach the original boundary endpoints to the two ends of this cut list. Each cell contains its assigned tag and lies wholly inside that tag's safe neighborhood. These cells can now feed the earlier split-at-the-tag and endpoint-cancellation argument. If the target interval is a point, its increment is zero and the partition can be empty.

## What disappeared and what did not

The checker needs only a finite list, exact rational comparison, and midpoint construction. It neither assumes compactness nor queries a completed real domain. If all that was supplied was a radius for each rational tag separately, the finite covering list is still missing, and [the irrational-cut counterexample](LOCAL-RADIUS-BOUNDARY.md) still applies. A successful receipt replaces a global width rule with explicit finite coverage at the requested tolerance. It does not turn unbounded production of those receipts into a consequence of one finite success.
