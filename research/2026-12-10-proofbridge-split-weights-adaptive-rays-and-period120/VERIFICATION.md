# Verification and scope

Use Lean 4.19.0 commit 6caaee842e94 for `lean TierRemainderCore.lean` and `lean AdaptiveBankCore.lean`. The [kernel receipt](LEAN.txt) checks finite split count cases, integer first-moment and pencil arithmetic, one missing degree-slot count, and determinant identities for two candidate normals. No `sorryAx` or native decision axiom is used. The real geometry, positivity and partner arguments, weight-vector quotient argument and local inverse proof are not fully formalized.

- With existing SymPy, run `python3 -B two-global-weight-heavy-moment.py` and `python3 -B equal-tier-pencil-guard.py`. These exact algebra replays check pencil intersections, guards, signed first moment and both leftover pairings; they are not scans of weighted geometries. The nonuniform exclusions themselves are separately audited hand arguments, including the exact all-split quotient/count proof.
- Run `python3 -B verify-adaptive-degree-six.py`. It checks 49 strict rational hexagons, compares 98 derivative/permanent identities, and checks full exact Jacobian rank for the selected bank, with both banks selected on some fixtures. The real hyperbolic derivative statement and uniform local inverse are hand proofs.
- From `cycles/`, run `node verify.js` and compare against `receipt.json`. This checks the actual finite consecutive-five graph, 22 tight graphs, integer rounding residue slack certificates and Smith exponents. The uniform arbitrary-ray transfer is a separate hand argument, not simulation through the proposed onset.

[Exact run receipt](REPLAY.txt).

