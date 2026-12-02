# Replay and evidence limits

Root independently rebuilt all six Lean modules from freshly staged, hash-checked sources using Lean 4.33.1, x86_64-w64-windows-gnu, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; exit 0. Python bounded algorithm control ran 40,113 exact cases with maximum depth 14, exit 0. Exact DP control matched the information bound for B=2…32 and B∈{40,48,56,64}, exit 0. Independently executed the exact Node second-moment certificate, exit 0. The latter two checks do not substitute for Lean.

Retrieve these two immutable dependencies into this directory (exact source, retain bytes):
* `SamuelAlexanderResearch/ThueMorseBits.lean`: [provider](https://github.com/Sodelin/Work-on-Samuel-Alexander-Research-/blob/19544a4d7608c8cc0d5a1205605c0f38631ca05f/lean/SamuelAlexanderResearch/ThueMorseBits.lean)
* `ThueMorsePhaseAliasing.lean`: [provider](https://github.com/Sodelin/Research-Commons/blob/d29e92f0f3474af82556769760aed00db4598972/docs/discovery/lean-bank/thue/ThueMorsePhaseAliasing.lean)

SHA-256 of the exact replay inputs:

- `Adaptive.lean`: `c5b718bc92c7718296a70d533423fef4956d3e92c8a38b6387b6995d46027fac`
- `Scattered.lean`: `7cdb4e4a59c1a629fb2c10e2377b17fa8b51e94709aa3a650a7337fe45e16a22`
- `optimal_query_small.py`: `6803a333d8f11b1a53caf974091565c0b947a07b883f0d23e35ca0c5eeb3a1de`
- `ThueMorsePhaseAliasing.lean`: `de25188df73a020f5efc29cdfadc2421076eecc65ecffdde9ca4edce0c809267`
- `SamuelAlexanderResearch/ThueMorseBits.lean`: `923b159560e08a002f6644e22b0fe921771c0fbef089e1ad58399793163797d1`
- `adaptive_optimal_all_B.py`: `034882a5fc8e5ca3fc4f6a087818c36dbcd75330633d2768ba769a8eac71d935`
- `OptimalStep.lean`: `cf01926114a375bd5ec7ee9e865af588421834dd7f437a45c299e24e8d5ee833`
- `OptimalDecode.lean`: `80b378d535556060802a004e5c9b1992409bc9e7fffa4c1fe8f1ce3d0952ef0b`

From this directory with the pinned Lean compiler and current directory on `LEAN_PATH`:
```sh
export LEAN_PATH="$PWD"
for f in SamuelAlexanderResearch/ThueMorseBits ThueMorsePhaseAliasing Scattered Adaptive OptimalStep OptimalDecode; do
    lean -o "$f.olean" "$f.lean" || exit 1
done
python optimal_query_small.py
python adaptive_optimal_all_B.py
node check-second-moment.cjs
```
The successful Windows run used the PowerShell equivalent. The key bounded theorem `ResearchCommons.Discovery.OptimalDecoded.recover_spec` proves `recover (fun i => t (x+i)) k = (x,k)` for `x<2^k`. The logical oracle-call count is part of that implementation, not a wall-clock measurement. The finite-B counting lower bound is still hand-proved. The unbounded adaptive no-certification result checks exact state-trace replay, not a resource bound for finite domains. See [Lean replay output](LEAN-REPLAY.txt) for axioms; there is no `sorryAx` in the printed claims. Matching-height / progression provenance is linked in the atlas but those modules were not rebuilt during this replay.
