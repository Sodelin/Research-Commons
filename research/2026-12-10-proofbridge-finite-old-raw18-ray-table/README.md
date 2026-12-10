# Exact finite-old degree versus new ray count for one quartic

For the fixed quartic with shape coordinates a=3x+y, b=x−3y, A=21/2, take K to be the inner oval and its interior defined by (A²−a²)(A²−b²)≥100, |a|,|b|≤A. The four old normals are x, y, 2x+y and −x+2y. Keep only finitely many old ridge integrals with finite piecewise-polynomial tests of degree at most d per piece. Count added normal lines at which one records the ordinary raw eighteenth moment about the fixed origin.

| Old degree cap d | Minimum new centered raw18 lines |
|--|--:|
| 0–9 | Impossible, even with the entire new angular spectrum |
| 10–11 | 16 |
| 12–13 | 12 |
| 14–15 | 8 |
| 16–17 | 4 |
| ≥18 | 2 |

This is a sharp **design** result for this one K up to null sets against measurable competitors. The lower bound holds for every allowed finite old bank, even one designed knowing the new lines. The upper constructs particular banks. Finite-bank nonuniqueness is realized by actual indicators, not merely failure of a separator. Complete old profiles are not finite piecewise-polynomial banks: **full old profiles plus a single centered raw18 line remains open**. No raw20 degree table is claimed.

- [Exact proof and equality structure](centered-raw18-exact-finite-old-degree-ray-table.md). Classical input: [Reznick’s homogeneous form of Sylvester’s rule of signs, Theorem 3.2](https://arxiv.org/pdf/1007.5485#page=9). The application is the forced real linear factor multiplicity of the quartic separator's top degree.
- [Actual one-line ties](centered-raw18-no-finite-old-spline-compression.md), using [the boundary signs and all-degree polynomial rigidity](finite-spline-boundary-obstruction.md).
- [Two-line design](centered-raw18-sharp-two-line-finite-old-design.md), using the earlier [every-angle two-companion proof and sign check](https://github.com/Sodelin/Research-Commons/tree/d9ac88b2d75061cc08b22ee0bfb60b31dfaf16d8/research/2026-12-10-proofbridge-quartic-every-angle-moment-repairs).
- [Sparse middle upper constructions](centered-raw18-finite-old-degree-sparse-upper.md) and [four-line design and higher-degree recurrence](centered-raw18-finite-old-degree-hierarchy.md). These appendices retain former intermediate lower bounds, superseded by the exact table above. The [polygon step guards](https://github.com/Sodelin/Research-Commons/blob/b7a90553b8a18cde6cb074e3b79476bd0b5da592/research/2026-12-10-proofbridge-quartic-polygon-masks-raw-sixteen/frozen-polygons-sixteenth-repair.md) bound the candidate before the degree-capped corrections are used.

Verification: independently reviewed hand proof, with exact rational/BigInt replays of the upper-design coefficient and sign certificates and the true oval sign inputs. No full Lean formalization. Reproduce locally with Node (tested on v24.22.3) by running each of the three included `*-replay.js` files; the earlier two-companion replay is at the immutable linked packet.

ProofBridge / Research Commons, 2026-12-10.
