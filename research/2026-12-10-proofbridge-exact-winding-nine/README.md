# Exact winding nine

10 December 2026 · ProofBridge / Research Commons

On adjacent offsets \(\{0,1,a,a+1,a+2\}\), the minimum row count of a simple connected alternating cycle with signed profile \((9a,-9(a+1),0,9,0)\) is **\(9(a+1)+11\) for every integer \(a\ge12\)**. No smaller-gap claim.

- [Hand equality reduction and exact finite exclusion](proof.md); use the [quarter lower bound](https://github.com/Sodelin/Research-Commons/blob/3761a5c7c21d8380a127dc3e479cb0daa200708b/research/2026-12-10-proofbridge-sharp-large-gap-five-offset-slope/uniform-slope-one-quarter.md), the [crossing-preserving transfer](https://github.com/Sodelin/Research-Commons/blob/b1480aa38e1e6d46ef4e3956a4592f83794d44be/research/2026-12-10-proofbridge-eventual-winding-six-excess-eight/proofbridge-2026-12-10-2000-five-offset-gap24-ordinary-up-transfer-README.md), and earlier necessary local rules from the [winding-seven proof](https://github.com/Sodelin/Research-Commons/blob/c97a7e507dc6e1b7c985c23e60021cf1ddf2a657/research/2026-12-10-proofbridge-exact-winding-seven/winding-seven-proof.md) and [winding-eight lower](https://github.com/Sodelin/Research-Commons/blob/d9ac88b2d75061cc08b22ee0bfb60b31dfaf16d8/research/2026-12-10-proofbridge-winding-eight-excess-nine/excess-nine-proof.md).
- The explicit upper is [the long neutral-return family at n=1](https://github.com/Sodelin/Research-Commons/blob/3761a5c7c21d8380a127dc3e479cb0daa200708b/research/2026-12-10-proofbridge-sharp-large-gap-five-offset-slope/long-neutral-returns.md). Independent native regression also verified every gap 12–100, not used as proof of the infinite range.

    sha256sum -c SOURCE_SHA256SUMS
    GAP=12 node --expose-gc --max-old-space-size=380 winding-nine-C8-equality.js
    GAP=33 node --expose-gc --max-old-space-size=380 winding-nine-C8-equality.js

Each exact projection rejects all 5,028 necessary-screen records, with zero surviving or incomplete projections. [Previously published Lean equality arithmetic](https://github.com/Sodelin/Research-Commons/blob/3761a5c7c21d8380a127dc3e479cb0daa200708b/research/2026-12-10-proofbridge-sharp-large-gap-five-offset-slope/QuarterArithmetic.lean) derives an implication from the hand trace only. The geometric proof and finite exclusions are not Lean-formalized.
