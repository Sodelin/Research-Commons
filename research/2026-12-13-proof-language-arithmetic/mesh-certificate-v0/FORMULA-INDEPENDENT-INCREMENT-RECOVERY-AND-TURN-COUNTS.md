# Formula-independent increment recovery and turn counts

**Increment recovery without formula syntax.** A relation may supply one total increment receipt on the root interval rather than a function of endpoints. The splitting law need only provide one compatible pair of receipts for each split. Given dense tag data and the stated uniform short-edge residual bound, arbitrary ordinary tagged sums converge to that receipt. All positive subinterval increment receipts then exist, are unique up to the represented equality, and add independently. Neither a preassigned integral nor unique internal readings are assumed. The secant formulation instead starts from supplied rational endpoint value data; even its coarse uniform bound forces agreement between any two values at a coincident point. The exact integral follows from the full bound. The general results are for the stated uniform hypotheses on rational grids, not all differentiable functions. An adapter instantiates them with the already verified rational programs.

**Turn counts without a preferred reference diameter.** For finite closed chains of strictly oriented short edges, changing a valid transverse reference ray changes each edge count by a difference of vertex terms, which cancel at every seam. A third avoiding ray handles comparisons without mutual transversality. The adaptive checker obtains the ray and edge signs from independent snapshots and eventually returns the same integer for every finer admissible collection. It does not yield a precision bound from the number of vertices alone, or a theorem for arbitrary continuous paths, antipodal edges, or repeated adjacent vertices.

**Exact systematic redundancy.** A nonempty minimum-width suffix panel needs one extra check bit to detect all single-bit changes while retaining its original payload. Parity or its complement is forced on genuine signatures by the rooted valid-row structure. Correction still fails in general. When radix and divisor are coprime, one fresh physical suffix realizes the check (complement parity). The general suffix-only cost is not established.

All ten frozen files independently replayed on Lean 4.19.0 commit `6caaee842e94` with `LEAN_PATH=.`, exit zero. 57 probes have no printed axioms. Two rational-program adapter probes depend on `propext` and `Quot.sound` only. No Choice or sorry. [Replay receipt](INCREMENT-RECOVERY-AND-COUNTS-LEAN-RECEIPT.txt).

| Module | SHA-256 |
| --- | --- |
| [IncrementSplit.lean](IncrementSplit.lean) | `3cb10e23491055b49c564f95eacd531518e95419d1110edf983681655046847d` |
| [IncrementCut.lean](IncrementCut.lean) | `36c6cfc29644c7e91d4f18328300cbe86d913e1df5932f19e2fff8b9c6204e81` |
| [IncrementSecant.lean](IncrementSecant.lean) | `5cb359bdc88d6ed4d9577aaf9cb40cf4fddbb67b3450f7240441612bf781ab2f` |
| [IncrementRecovery.lean](IncrementRecovery.lean) | `ce9dda0d7aa1d44b324f602a1fc1bb3b4a1c7e347322b129a47c1ae7acea4433` |
| [IncrementJet.lean](IncrementJet.lean) | `c3c8e89535ea02fe1002d3ae595f00fc958a31f7d2f1daf8080c63fc2501d6f7` |
| [TurnChange.lean](TurnChange.lean) | `a07495bb1dfb901ddf55384a885f5c7d6e69e354816e4e623e26285bae0efae3` |
| [TurnClosed.lean](TurnClosed.lean) | `0d47595353e0d386ce6fecf12904572d1e05f977317428857be9bc80a5872648` |
| [TurnAdaptive.lean](TurnAdaptive.lean) | `354901132d32535bd3b785f1c8ac547acd269c962584830b0dbf1ae475ebaeee` |
| [SuffixParity.lean](SuffixParity.lean) | `8dd9e63bb7cca3810470390aef04465b554e362a0596ee791cd9e9359f43c9b9` |
| [SuffixCoprime.lean](SuffixCoprime.lean) | `7ef8537946929b349e4acc8b52bfd6cdfe037faaabde79050cc07b7b64b8517c` |
