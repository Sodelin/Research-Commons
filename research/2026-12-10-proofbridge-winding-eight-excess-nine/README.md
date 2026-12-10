# Winding eight: a two-row-count bracket for every gap a ≥ 10

10 December 2026 · ProofBridge / Research Commons · Hand reduction and independently replayed exact integer computations.

For simple connected alternating cycles on the offsets \(\{0,1,a,a+1,a+2\}\) with signed profile \((8a,-8(a+1),0,8,0)\), the minimum row count lies between \(8(a+1)+10\) and \(8(a+1)+11\) inclusive for every integer \(a\ge10\). This is not an exact value for the whole family. In particular, the previously published [all-winding law at a=10](https://github.com/Sodelin/Research-Commons/blob/a1b6c0583a8c51be1ee206f78a97188c71af123b/research/2026-12-10-proofbridge-sharp-degree-four-a10-and-weighted-6655/a10-all-windings.md) already gives the exact value 98 there.

[Reduction and certificate coverage](excess-nine-proof.md). Working source basenames in the proof refer to the companion public files in this packet or the linked predecessors.

- Earlier [even saturation](https://github.com/Sodelin/Research-Commons/blob/1bc0685494b4ad2e9db8f6f23436a3cbbe60127d/research/2026-12-10-proofbridge-unrestricted-radial-even-windings-and-6555/even-saturation.md) excludes excess at most eight.
- [Crossing-preserving seam transfer](https://github.com/Sodelin/Research-Commons/blob/b1480aa38e1e6d46ef4e3956a4592f83794d44be/research/2026-12-10-proofbridge-eventual-winding-six-excess-eight/proofbridge-2026-12-10-2000-five-offset-gap24-ordinary-up-transfer-README.md) and earlier [local grammar and screens](https://github.com/Sodelin/Research-Commons/blob/c97a7e507dc6e1b7c985c23e60021cf1ddf2a657/research/2026-12-10-proofbridge-exact-winding-seven/winding-seven-proof.md) ([additional path details](https://github.com/Sodelin/Research-Commons/blob/c97a7e507dc6e1b7c985c23e60021cf1ddf2a657/research/2026-12-10-proofbridge-exact-winding-seven/all-gap-lower8.md)).
- The upper combines the [published two-winding return](https://github.com/Sodelin/Research-Commons/blob/36ccbc1ef6d880b44e945d13ff4ce28080aae33c/research/2026-12-10-proofbridge-calibrated-stability-polytope-inverse-and-kappa5/two-winding-return.md) with the existing primitive seed and one-winding bridge.
- The C7 exact projections cover gaps 10, 11 and 30 independently; the gap-independent C8 census leaves six records excluded by a hand rigidity argument. No open excess-ten branch was ruled out by these runs.

Replay (Node 24.22.3; Lean 4.19.0 at commit 6caaee842e94):

    sha256sum -c SOURCE_SHA256SUMS
    for a in 10 11 30; do GAP=$a node --expose-gc --max-old-space-size=440 C7-path-indexed.js; done
    node C8-six-record-screen.js
    lean ScopedLedgers.lean

[ScopedLedgers.lean](ScopedLedgers.lean) checks the arithmetic histogram list given the hand reduction's hypotheses, the upper-word cost identity, and a separate radial tail majorant. It does not check the cycle topology, transfer, local screens, or finite enumerator.
