# Bounded midpoint root search and exact numerator checks

Lean 4.19.0 replay exited 0 for the exact files below.

- MidpointProbe carries each returned bracket's represented original root in the returned local interval, along with its containment in the outer interval. The finite left-first search takes a caller-supplied depth and uses exact reduced rational midpoints. Search tests exact original endpoint zeros and sign changes of the computed squarefree support. On a miss the complete checker keeps its original finite-grid fallback. A miss proves neither a nonzero denominator nor absence of roots.
- The earlier repeated-root quartic on [0,2] returned the bracket [0,1] in the executable raw controller at depth 1. A separate repeated-root quartic saw positive support at 0, 1, 2 and was missed at depth 1; the actual bounded search succeeded at depth 2. Its original polynomial vanishes exactly at 1/4.
- RawNumeratorZero provides an independent exact point check: integer-pair Horner on original numerator coefficients, without using the row's common denominator in the computation or computing a multiplicity basis. Lean proves exact equivalence to the original evaluation's zero test for any valid row and emits an exact in-window zero certificate. The implemented point checker is separate from the midpoint controller. It hit both a simple and a double root at 1/2 and rejected a distinct point, 2/3.

The point test and all regression lemmas report propext; represented root transport and the complete wrapper also use Quot.sound. No reported new declaration uses Classical.choice or sorryAx. The examples say nothing about uniform practical search depth or all same-sign cases.

- `QuarterSplitBoundary2005.lean` SHA-256 `7e166b4d9e091c3bbe5e600e91b766b21b82ce32fd25b5b0f9c8d79415870cb3`
- `MidpointProbe2005.lean` SHA-256 `ee5537ff7a98fd698f322ae7c7ec83c447f5f56e445c7fbaedf8386cfb3e7695`
- `RawNumeratorZero2005.lean` SHA-256 `d26d1c1999ab9748736ea83e406b72a21306050659d7a356cba10ad5a76c3f90`
