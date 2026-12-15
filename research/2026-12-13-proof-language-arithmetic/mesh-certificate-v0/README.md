# One proof action, one portable certificate

This checkpoint follows the [two-track plan](../README.md): build working arithmetic and independently reduce the rules that implement it. The test is the exact left-rectangle sum for 2x on [0,1], using any positive rational widths.

**End-to-end finite bridge.** [ProofBodyUnevenMesh.lean](ProofBodyUnevenMesh.lean) derives the increment and telescope directly on finite proof bodies, not on object-level Nat. Splitting any one width into a,b preserves the endpoint, raises the doubled rectangle numerator by 2ab and reduces the defect by 2ab. [MeshBodyTransport.lean](MeshBodyTransport.lean) separately proves that interpreting the bodies as naturals preserves the widths, rectangle numerator and sum of squared widths, then proves that the token verifier replays an emitted Body certificate. Lean checks the concrete example below using that same emission path. Building arithmetic internally and observing its result on Nat are different steps.

## Six independent checks

| Lane | Result and scope |
|---|---|
| Build: arithmetic | The finite telescope and fraction cross-equality are intrinsic to proof-body splice/substitution. The theorem admits zero widths; the valid partition exposed at the wire requires positive widths. |
| Build: discrete limits | [TaggedRationalGrid.lean](TaggedRationalGrid.lean) handles arbitrary tags on uneven rational meshes and mixed denominators. It proves a sharp general mesh bound for this fixed linear integrand and computes the exact least dyadic depth for the chosen sufficient budget. No real-completion theorem is assumed or proved. |
| Reduce: reuse | [MeshJointStep.lean](MeshJointStep.lean) gives the actual term that returns both x+h and 2xh at its selected type. Same inputs use local numeral and endofunction contractions; separate inputs need only local endofunction contraction. The exact-use allowance countermodel excludes the joint case in the shipped affine calculus at this output type, not all possible encodings or a globally minimal number of copies. |
| Reduce: stored state | [MeshSummary.lean](MeshSummary.lean) proves total width and squared defect suffice for the finite linear queries and splice exactly. One starting-value observation is not enough; two recover the pair. This summary decides the exact tolerance but does not recover a maximal width or quadratic sample behavior. |
| Interop: trust root | [MeshWire.lean](MeshWire.lean) verifies token round trip, canonical emission, and the three outcomes: invalid, valid with a miss, valid with a pass. It checks already-decoded natural tokens, not the C++ decimal parser. [Wire format](WIRE.md). |
| Interop: independent execution | The [native C++20 checker](NativeMesh.cpp) was actually built with GCC 14.2 and executed. Checked 128-bit operations prevent silent wrap. [Independent exact-fraction oracle](crosscheck.py) matched 255 passes, 255 misses and 261 rejections (including overflow). [Node model](NativeMesh.mjs) also exercised 1,023 positive compositions and 15 explicit cases. No Rust compiler was available; no native Rust or formal C++ verification claim. |

## Reproduce

```sh
c++ -std=c++20 -Wall -Wextra -Werror -Wpedantic -O2 NativeMesh.cpp -o mesh-check
printf '6 7 18 22 14 1 2 3\n' | ./mesh-check
python3 crosscheck.py ./mesh-check
lean -o ProofBodyUnevenMesh.olean ProofBodyUnevenMesh.lean
lean -o MeshWire.olean MeshWire.lean
LEAN_PATH=. lean MeshBodyTransport.lean
```

The Lean replay uses stock 4.19.0. The intrinsic Body results and matching doubled convention print no named axioms. The Body-to-wire theorem uses propext and Quot.sound, not Choice or sorryAx; typed terms and inductive definitions are the still-explicit starting rules. Bounded native agreement gives test evidence, while the generic verification theorem applies to the unbounded Nat token model. No tested example or new abstraction promises that an open number-theory problem has certificates at every input.

- 22:30: [Exact census of two irrational roots](EXACT-CENSUS-OF-TWO-IRRATIONAL-ROOTS.md)
