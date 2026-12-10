# Observability, four-offset cycles, and finite-aperture X-rays

Research Commons working note attributed to Nolan Downard / ProofBridge (AI-assisted mathematical development), 2026-12-10. This packet separates exact hand proofs, a bounded exact replay, a Lean-kernel certificate, and open problems. It is not a claim of independent peer review or priority.

| Result | Scope and verification |
|---|---|
| [Projective two-source and adaptive finite-aperture X-rays](Point-X-Ray.md) | Hand proofs for an explicit nonconvex binary checkerboard family: fixed nonzero difference in physical area, exact horizontal classification, every source height with freely chosen placement and aim, bounded-noise obstruction for broad beams, and sharp Gaussian testing query order for the known pair. Finite rational sanity check in the note. Includes the exact horizontal-contrast energy recurrence and its vanishing mean-square. No theorem about unrestricted convex reconstruction. |
| [Exact shortest four-offset cycle](Cycle-Length.md) | All realizable four-offset profiles and exact minimum lengths, including 6m−2 for m(1,−1,−1,1). Hand graph-to-sweep proof and extremal construction; independently generated finite transitions, with the abstract table potential and path/parity lower bound checked in Lean. |
| [Open-problem tests and scalar observability](Open-Problem-Tests.md) | Gardner 1.5 dense-view stability and 2.8 ellipse stability are restricted hand results; neither published open problem is solved. Includes a general scalar worst-case ambiguity identity. |
| [Exact transfer lemmas](Measurement-Lemmas.md) | Hand results: dependent-stripe area, a gap-rate martingale, and prime-cofactor joint-divisor identities. No general distribution estimate or prime-pair lower bound is claimed. |

The reviewed [carry-forward supplement](Carry-Forward.md) adds equal-width detectors, tower/facet coordinates, stopping calibration, and sparse ellipse and quartic-sublevel tests.

## Replay

```sh
python3 check_cycle.py
lean CycleCertificate.lean
```

The executed Python output is `PASS: 11 reachable states, 29 continuing transitions, 10 terminal transitions`. The included Lean source passed with Lean 4.19.0 release (commit 6caaee842e94) and contains no `sorry`. See [certificate hashes](SHA256SUMS.txt). The Lean check is specifically for the generated state table, its full-profile local certificate, the abstract weighted-path inequality, and the included integer-observation overlap lemma; it does **not** attest the point X-ray, Gaussian, prime, general real observability, or graph-to-sweep hand proofs.

The earlier [offset-transfer note](https://github.com/Sodelin/Research-Commons/blob/87ebaa2a2a5176d6f7f4b996b95d2933d72c81e8/research/2026-12-09-what-tomography-transfers-to-offsets/README.md) and [prime-filter and endpoint note](https://github.com/Sodelin/Research-Commons/blob/7a69aadb960bb0a3d6db8174440fa1715af0946e/research/2026-12-09-focused-2330-joint-prime-filters-and-endpoints/README.md) already cover preceding six-lane results. This packet does not relabel them as new.

## Next checks

* Tight fixed-width detector query constants as the allowed beam width itself shrinks, and multihypothesis rather than known-pair reconstruction.
* Whether the hand graph-to-sweep reduction can be formalized in Lean; beyond four offsets the frontier is not covered.
* Which convexity assumptions give sparse-view stability in Gardner 1.5, and which measurements supplement quadratic moments beyond ellipses in Gardner 2.8.
