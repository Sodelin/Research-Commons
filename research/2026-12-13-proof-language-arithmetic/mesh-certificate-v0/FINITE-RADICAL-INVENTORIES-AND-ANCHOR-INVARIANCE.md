# Finite radical inventories and anchor invariance (13:40 UTC)

Lean 4.19.0 (6caaee842e94); independent exit 0. All 15 printed probes have empty axiom lists.

- From a finite roster of squarefree factors with positive powers and supplied head-vs-tail coprimality certificates, Lean builds the common divisor of the source and its derivative and the coprime cofactor line by structural recursion. Given the common-factor and radical-row degrees, the computed derivative-GCD and quotient scans return exactly those two degrees. The corresponding multiplicity-one product is itself stock-squarefree. This certifies any such roster; it does not discover one on arbitrary polynomial input or assert literal integer-row identity for the normalized quotient.
- The actual raw checker preserves the entire optional report under independently nonzero scalings of input rows as long as both triples satisfy their exact sum relation. A shared scaling automatically preserves the relation. This is distinct from claiming arbitrary independent scalings preserve the sum.
- Independently moving each admissible prefix anchor leaves the crossed signed contrast exactly invariant and preserves every strict cut and the comparison. The individual endpoint gap readings can change, but their difference cannot. The proof uses no common path selector.

Replay SHA-256 (source order): `a24d8cfcbeb09c514e5881e5f93184d87e4c91bf9909fee8caa55530368ec819`, `a7e6bf28c3541c4089c1041bce196e8d107b9c2b35d5c32dfa142fd6ba9b40b6`, `1d7788ebfe9d055b1f9347dfb9508a4503d3a69128a0d1d5e318a225f1585047`, `d352594e212cddabce4dcfa78eca9400756c31fee3b803e097cebe4590a4a06b`.
