# Exact all-secant checks from neighboring grid steps

Nolan Downard's derivation-language project. Advances [neighbor slope windows](NEIGHBOR-SLOPE-WINDOWS.md).

[Lean theorem](SecantPairs.lean): two-sided cleared slope agreement for all pairs of neighboring edges in an arbitrary finite window is equivalent to the same agreement for all pairs of secants inside that window. The proof telescopes in each secant independently and loses no tolerance. Ordered increasing coordinates give the usual slope interpretation; the cleared identity itself is more general.

[BigInt checker](CheckSecantWindows.mjs): for a sorted integer grid, check all windows up to a requested span by scanning elementary edges once. A sliding minimum and maximum hold the eligible slope extremes. Comparing these extremes is sufficient because a long secant is a length-weighted average of neighboring slopes. A failure names the two literal edges. Every edge is inserted and removed at most once in each queue; this is linear in comparisons and accesses, not constant-time big-integer arithmetic. A deterministic exact checker needs every height in the worst case: on a zero-height grid with at least three points in one eligible window, changing a single unread height can create a failure.

Stock Lean 4.19.0 accepted the theorem locally with the printed axiom report. The native checker independently passed all 29,160 bounded cases in [the replay](CheckSecantWindows.test.mjs) against direct enumeration of all pairs of secants, including failing-edge validation. The implementation is not itself kernel verified.

## Companion hand work and limits
- Independent uncertain endpoint readings have an exact adjacent error budget from the sum of their radii. Shared offsets cancel; correlation calls for checking difference extrema rather than separate absolute budgets.
- Symmetric secants of rational polynomials have a finite expansion in even powers of the step. Combining dyadic scales cancels one term at a time and recovers the exact formal derivative once none remain.
- For passage to real inputs, hold the physical edge fixed while refining its endpoint values. Only edge increments need to stabilize; a vertical anchor is needed only if absolute accumulation values matter. Finest-scale edges can oscillate even when the tables converge uniformly.
- A lower curvature bound yields sharp finite restrictions on midpoint refinement rewards, with an upper extremum attainable by leaving a cell untouched or splitting exactly at the center.
- Reciprocal construction remains tied to a signed separation from zero in the explicit Cauchy-name model; it does not require an arbitrary equality test. Together with the checked split-channel decomposition this distinguishes the two possible division failures.

These tests certify a supplied grid, not all future grids or arbitrary real differentiability.
