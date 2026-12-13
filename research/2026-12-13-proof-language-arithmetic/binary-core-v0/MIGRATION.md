# Mesh and irrational-name migration into the shared core

Both old branches now import the same `BinaryFamily.Body` rather than declaring it again. The √2 constructor uses a small checked prefix-order module, not a copy of the full factorization snapshot. The mesh branch retains its extra fraction and rectangle rules. The two original wire semantics and their respective transport proofs are preserved, and all of them now import together through `BinaryFamily.lean`.

## Exact test

Stock Lean 4.19.0 and Lake built the aggregate package (16 build steps, exit 0). The existing source proofs are preserved after dependency extraction, no new Choice or sorryAx in these migrated declarations. This migration covers the Body constructors and token replays, not the entire tagged analysis and irrationality archive.

- `lake env lean --run EmitMesh.lean` emitted byte-identical `6 7 18 22 14 1 2 3` plus newline. SHA-256 `2c1e7ff3dd2ae494133cf79dd2da5f7832710c216517ab08b626ae135335bbd0`. The separately recompiled public C++ checker returned `VALID pass`.
- `lake env lean --run EmitRoot.lean` emitted byte-identical `3 11 1` plus newline. SHA-256 `6b1ec280ea96ea77f11ae5b643e3b9ec60ff8d6d1dd9cb0ac0ec0d4a6a7712a9`. The old separate Node checker returned `ACCURATE` for the cube interval `[1331/1536,1728/1536]`.

Original portable checkers are in [mesh-certificate-v0](../mesh-certificate-v0/) and [irrational-name-v0](../irrational-name-v0/). Standalone historical fixtures have not been overwritten. This tests representation-independent migration; it is not a speed result or a general formalization of C++/Node.

## Representation handoff

A hand telescope proves the same equality at each step; `MeshBody` defines widths, area and squared defect by finite recursion, and `MeshTransport` proves the Nat oracle and emitted record match. A hand bisection proves a squared inequality for each new scale; `Sqrt2Body` represents order by the existence of a prefix suffix and chooses the digit by its checked midpoint comparison. `Sqrt2Transport` proves it has the same accepted numerator as the existing token program. Sharing a module changes neither statement.

Next: use one common packed-byte framing for the three small wire protocols, prove its decode/encode and malformed-input theorems, and replay identical decoded records with an independent verifier.
