# Exact root counts at zero seams

When two closed strictly monotone cells meet at a rational root, their union has exactly one completed root class, represented by the seam. The orientations can be the same or opposite. The proof never chooses a side for an arbitrary completed real: a strict relation to any separate rational anchor would put the root in a half whose unique root is the seam, yielding a contradiction.

The finite checked compiler now accepts zero among the proposed rational cuts. It merges the two incident monotone cells into one isolated-root panel and accounts for the seam only once. Repeated cuts and differently encoded aliases of the same rational are coalesced before they can become fake cells. An independent count audit verifies that the raw sum of closed-cell hits differs from the corrected count by one for each zero internal seam. This arithmetic identity is separate from the constructive coverage proof.

The cubic regressions count two distinct roots for x³−3x+2 on [−2,2] through cuts −1 and 1, even with extra aliases of the cut at 1; one distinct root for x³ with an interior cut at 0; and three for x³−3x. A separate integer factor certificate proves that any rational simultaneous zero of a cubic and its derivative divides the cubic twice and leaves an explicitly computed affine factor. That module characterizes all rational roots of that factorized cubic; completed coverage in the pipeline above comes from the seam theorem.

- [ZeroSeamGlue2255](ZeroSeamGlue2255.lean)
- [ZeroAwareChain2255](ZeroAwareChain2255.lean)
- [ZeroSeamCountAudit2255](ZeroSeamCountAudit2255.lean)
- [ZeroAwareCubic2255](ZeroAwareCubic2255.lean)
- [CubicCriticalFactor2255](CubicCriticalFactor2255.lean)

Lean 4.19.0 independently replayed all five files with exit 0. Main declarations depend only on propext and Quot.sound. This supports supplied certified rational cuts; it does not yet synthesize cuts for every cubic, particularly near irrational critical points.
