# Six layers: range certificates for accumulation

Status: hand proof. The exact tagged mesh and rational representation already have checked components; the range-certificate theorem and its integration with those components are not yet Lean-checked. Read alongside [the common-refinement bridge](CONVERGENCE-BRIDGE.md).

## One: representation

Use rational cut points in increasing order and a rational height sampler on a closed rational interval. A cell records its two endpoints and a lower and upper rational height. The receipt for a cell is that every rational point of that closed cell has height between the two bounds. This receipt is a mathematical obligation. It cannot be inferred from checking a finite set of tags.

## Two: finite checking

Scale the lower and upper heights by the width of their cell and join the lower amounts and upper amounts separately. This yields a lower and upper total. Any tagged total for that partition lies between them. Exact grid alignment and rational readback from the existing checker can be reused. Negative heights are allowed. In the hand argument, signed height is input data, not an extra inference rule.

## Three: agreement across different partitions

For two valid certificates of the same sampler and interval, merge their cut points. Choose any rational tag on each resulting piece. Its height is in both parent cells' ranges. Replacing each parent width by its piece widths leaves its original lower and upper totals unchanged, by distributivity. Thus this one refined tagged total lies in both certified intervals. The two certificates need not share tags, cut points, or a producer.

## Four: precision without a global continuity rule

Suppose a producer returns such a certificate with total interval width at most any requested positive rational allowance. Take successive requests by halving, and report the lower total from each certificate. Two reported lower totals differ by at most the larger of their two certified widths: if one starts later, its start is at most the end of the earlier-starting interval, because the intervals intersect. This produces a rational Cauchy name, and a second producer names the same value by the same cross-certificate argument. There is no assumption that the individual enclosures are nested. The procedure still requires a producer or an explicit witness rule at every requested precision; checking one certificate will not build the next.

A uniform continuity rule gives one producer: take a fine rational mesh, sample one point per cell, and use the local allowance on either side of the sample. But the interface is strictly broader. For the height that is one at an interior rational point and zero elsewhere, surround the exceptional point with one short cell and set the other cells' bounds to zero. Choose its endpoints strictly on either side of the point. The total uncertainty is only the width of that cell, even though there is no uniform continuity rule. This example does not turn point samples into range proofs.

## Five: a precise reuse path for calculus

Adjacent certified intervals can be joined. Choose the separate allowances so their combined width fits the requested allowance, then concatenate their partitions and retain the two sets of range receipts. At the common endpoint, both receipts hold independently. This proves additivity of the resulting names by comparing with any other whole-interval producer. The derivative of accumulation still needs the local continuity argument from the bridge; the isolated-spike example shows why the weaker integration interface cannot give that statement everywhere. The converse slope-to-accumulation direction still has its own increment bound.

## Six: scope and Lean target

First prove common-refinement agreement for the existing rational mesh representation. Then prove that a precision-indexed producer of certified intervals gives a name, with the larger-width agreement bound above. Finally test a previously checked polynomial formula through this interface and formalize the isolated-spike control case. This separates three claims that were easy to conflate: replaying finite arithmetic, proving a rule that produces certificates at every precision, and transferring a result to a real-number interpretation. None of them is a new bound for the Riemann Hypothesis.
