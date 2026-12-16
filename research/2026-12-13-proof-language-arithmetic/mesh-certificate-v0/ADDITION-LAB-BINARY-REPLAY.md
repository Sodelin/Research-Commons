# Common binary transport for both addition systems

The isolated proof reconstruction uses canonical least-significant-first Bool lists and a verified ripple-carry implementation. `LabBits.binary` and `LabBits.binaryB` establish that either calculus's closed equality judgment holds exactly when its two terms yield the same binary output. Together with the existing direct translation, this yields an independently chosen third computational representation for the shared **closed** fragment. It is not a literal replay of either handwritten implementation (insertion loop or quotient procedure), and no interchange parser for arbitrary proof syntax is certified.

Lean 4.19.0: standalone source and incremental aggregate checked. The binary equivalence proofs report propext, Classical.choice and Quot.sound; this differs from the axiom-free closed hand derivations and from the independent semantic finite-probe theorem. The older analysis of bare versus strengthened open equality remains unchanged.
```
cd07dc3db5309bb3e3dd75800b0ccdf68a5a64ebc80c04b3a9cf1133e923a53f  Bits.lean
80716e2a36036985d884f92a17766ef7f1f0afaeeec81f2f6f68b783916a1fed  LabBinaryFlatIntegration0726.lean
```
