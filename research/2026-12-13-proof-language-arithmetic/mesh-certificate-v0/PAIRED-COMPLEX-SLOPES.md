# Complex and split-complex actions on paired secant limits

Nolan Downard's derivation-language project. Reuses [the arbitrary rational secant path](SLOPE-PATH-LIMIT.md) and [quotient negation](REAL-NEGATION-AND-SECANTS.md).

Both coordinate samplers can use the same arbitrary rational window path. If the width budget tends to zero for each sampler, the pair of slope names converges to the pair of sample names. The complex unit swaps the coordinates and reverses the new first coordinate; the split-complex unit just swaps them. Lean proves that both actions commute with this paired limit. Two complex actions reverse both signs, while two split-complex actions restore the original pair.

This proves calculus transport for a real rational parameter with paired outputs and the two unit actions. It does not prove complex or split-complex differentiability with respect to a two-coordinate input, full multiplication or division on the completed carrier, or any contour-integral theorem. The split zero-divisor example already holds in integer coordinates: the distinct pairs one with one and one with negative one are both nonzero, but their product is zero. A split-complex quotient cannot divide by an arbitrary nonzero increment.

Stock Lean 4.19.0 accepted the exact source; the axiom reports are included. SHA-256: `c139a9e418baf2d1fd556b36f073ad1dc619a6cafc40c92fe2e3b3feb690481d`.
