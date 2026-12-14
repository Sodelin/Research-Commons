# Strict polygon readouts, the reference diamond, and uneven meshes

This extends [the actual polygon midpoint theorem](ACTUAL-POLYGON-CONTOUR.md) without replacing or changing its imports.

- [PolygonNames](PolygonNames.lean) proves the equality of both strict rational threshold tests for actual polygon readings and the signed crossing count times the actual diamond reading. The proof does not assume the rate as part of admitting a reading, and proves it for every stock satisfying the clearance and exact-payment interface, with an actual such stock supplied at every positive resolution. [QuadraticNames](QuadraticNames.lean) is the reusable transfer: a certified inverse-square gap preserves strict thresholds with an explicit change of margin. Neither proof assumes completed contour values. [RayRescale](RayRescale.lean) shows that pole avoidance and the half-open crossing count are invariant under positive vertex rescaling, even if each vertex uses a different scale; retaining closure still requires matching the two copies of the start vertex.
- [Diamond](Diamond.lean) maps a right-side square midpoint reading to the actual diamond's east-to-north side by an exact Gaussian similarity, including odd mesh sizes and the central cell. Its real component is exactly zero; the four oriented sides give four times the one-side imaginary reading. That normalized reading lies in an actual scalar endpoint band of width at most twice the reciprocal of the resolution. The final adapter identifying those bands with the earlier square/circle strict-name interface, including the sign treatment after applying the crossing count, remains open in Lean.
- [EdgeOverlay](EdgeOverlay.lean) compares actual tagged readings from two unrelated nonuniform meshes of the same segment. It uses overlap lengths from both partitions and clears different coordinate denominators and exact-payment stocks. [EdgeMidpoint](EdgeMidpoint.lean) specializes that to uniform midpoint readings of each of the three actual triangle sides. [UnevenTriangle](UnevenTriangle.lean) derives first-order cancellation for all three independently tagged nonuniform partitions together whenever each physical width is at most the reciprocal of the resolution. The stock and actual cell payments are still explicit inputs. [UnevenGuards](UnevenGuards.lean) independently discharges every local tag guard from one vertex separator after the fixed rescaling, at all rational tag locations on all three sides. The transfer written here is for triangles, not an arbitrary nonuniform polygon theorem.

## Lean verification

Verified and independently replayed with Lean 4.19.0, commit `6caaee842e94`. The uneven-mesh and diamond results used GPT-6.3 Astra; the coordinator independently replayed both and built the polygon threshold and separation bridges. Main results print only `propext` and `Quot.sound`, with `RayRescale` and `QuadraticNames.toll` printing only `propext`. No `sorry`, new axiom, or classical choice. Compile imports first with `LEAN_PATH=. lean -o NAME.olean NAME.lean`. The original `Polygon.lean` and `PairedContourJoin.lean` are unchanged.

- `QuadraticNames.lean`: `38af50dce2628c1b43dde9569acd6d29fa9a4fe461b8dd5b8506dcd9ed3f8fee`
- `PolygonNames.lean`: `bbd99d41afbba0ed3da15694f8c810907b89867d39ca7eae1e232f2b3f2fc6f5`
- `RayRescale.lean`: `9adc7510c913a733419932c00ad5ea38545dfe8c70d1289fe5130fcc0b674c95`
- `EdgeOverlay.lean`: `31d159d2e68036b73fc110d3202db635634cb389a91ce9ee75dbbcb54653423c`
- `EdgeMidpoint.lean`: `fc1f52b1319e4035bc22c8c74285fe9657a349917c109d1b4b23e820d6e15455`
- `UnevenTriangle.lean`: `e80b64f8b55c775d86304d96c7b648cb429486363d073d86293169f98afb76d6`
- `UnevenGuards.lean`: `2077f16743abd194e683f5b7d18ffef23682997073dee884018e62965dc4f970`
- `Diamond.lean`: `09a5dfaab1d2ed3aa40a6100efb32275cdb45ebc21a578303475705bed4802a7`
