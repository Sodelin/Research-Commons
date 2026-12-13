# End-to-end executable replay

The [Lean program](BodyEmit.lean) builds the widths 1,2,3 as proof bodies, emits natural tokens through the proved transport, and prints them as ASCII decimal. It was piped directly into the independently compiled native checker. The [7/18 record](generated-pass.mesh) returned `VALID pass`, and the [1/3 record](generated-miss.mesh) returned `VALID fail`. Both commands exited 0 in the default mode. This checks the integration path on two actual cases; no formal proof of the external decimal parser or checked 128-bit implementation is claimed.

After the two dependency builds in the [checkpoint](README.md), run:

```sh
LEAN_PATH=. lean -o MeshBodyTransport.olean MeshBodyTransport.lean
LEAN_PATH=. lean --run BodyEmit.lean | ./mesh-check
LEAN_PATH=. lean --run BodyEmit.lean miss | ./mesh-check
```
