# Winding three: the last low-gap cases

Use the exact normalized paired-crossing menu \(S=\{0,a,b,D,T\}\), with coprime positive \(a\ne b\), \(D=a+b\), \(T=a+2b\), and signed profile \((3a,0,-3D,3b,0)\) in this order. Write \(N=3D+k\) for the selected-row count. The all-gap winding-three saturation proof excludes \(k\le2\). The preceding upper word covers \(a\ge5\), and the alternate low-gap note covers \(a\ge3,b\ge2\). This note adds exact \(k=3\) for \(a=1,b\ge3\) and for \(a=2\) with odd \(b\ge3\), plus two exact small exceptions.

Combining those proofs with the independently established exact sparse rays at \((a,b)=(3,1),(4,1)\), the complete winding-three minimum is:
| Reduced gap pair | Exact \(N\) |
|---|---:|
| \((1,2)\) | 13 |
| \((2,1)\) | 14 |
| \((3,1)\) | 16 |
| \((4,1)\) | 19 |
| all other coprime positive \(a\ne b\) | \(3D+3\) |
The \((3,1)\) and \((4,1)\) rows follow from the separate all-length affine-potential sparse-ray result, with respective formulas \(6m-2\) and \(\lceil(27m-7)/4\rceil\). Our additional finite check at \((4,1)\) is corroboration, not a new all-length result. No statement is made here for winding \(m\ge4\).

An ordered pair \((A,B)\) is plus label \(A\) at the current row and minus \(B\) at its successor, so the row step is \(A-B\).

## \(a=1,\ b\ge3\): \(k=3\) by an integer row word

Use the cyclic word, starting at row zero,
```
(D,a) (D,b)^3 (0,T) (0,b) (D,b)^(b−2) (a,b) (0,b)
(D,b)^(b−1) (T,b) (D,a) (D,b) (a,b) (D,b)^(b−3).
```
Its row blocks in traversal order are \(\{0\}\), \([b,b+3]\), \(\{2-b\}\), \([2-2b,-b]\), \(\{1-2b\}\), \([1-3b,-2b]\), \(\{1-b\}\), \(\{1,2\}\), and \([3-b,-1]\) (empty at \(b=3\)). Account for the adjacent run endpoints only once as listed; the last transition returns to zero. These sets are pairwise disjoint, with union \([1-3b,2]\cup[b,b+3]\). Shift columns down by \(b\). The changed negative destinations \(b,2-b,1\) are replaced by \(1,3,2-b\). The entries 1 and \(2-b\) are deleted destinations, and 3 is absent unless \(b=3\), when it is the deleted \(b\) destination. All replacements are distinct. Thus columns are distinct too. The label counts are three plus at 0, \(3b\) plus at \(D\), \(3D\) minus at \(b\), and two \(a\)'s and one T per sign.

## \(a=2,\ b\ge3\) odd: \(k=3\) by an integer row word

Use
```
(0,a) (0,b)^2 (D,b)^(b−1) (D,a) (D,b)^2 (a,b)
(D,b)^(b−1) (T,b) (D,b) (0,b)^2 (D,b)^(b−2) (a,b) (0,T).
```
The runs reach sequentially \(-2,-b-2,-2b-2,-4,b-4,b,2,2b,3b+2,3b+4,2b+4,b+4,3b,2b+2,0\), with intervening \(D,b\) moves going by steps of two. The selected row set is all evens from \(-2b-2\) through \(2b+4\), together with odds \(\{-b-2,b-4,b-2,b\}\) and the progression of odds \(b+4,b+6,\ldots,3b+4\). These are disjoint and have \(3D+3\) elements, equal to the word length, so the visited rows do not repeat. After shifting columns down by \(b\), the two minus \(a\) destinations \(-2,b-4\) and the minus T destination 0 are changed to \(-b,-2,b+2\), respectively. The middle is a deleted destination and the other two are missing odd rows. The plus normal counts are six at 0 and \(3b\) at \(D\), while the minus normal count is \(3D\) at \(b\). Each sign uses \(a\) twice and T once.

## Exact small cases and finite completeness

For the target winding \(+3\), the paired-crossing lower bound forces at least one canceled pair at both \(a\) and \(T\), at every \(k\). Any budget \(k\ge3\) therefore admits only the candidate multisets \(\{a,T\}\) plus an unordered size \(k-2\) multiset of labels from \(S\). For each candidate, assign that list in addition to the target positive/negative signed multiplicities. Rotate the single cyclic word to an occurrence with next-minus label \(a\), translate its starting row to zero, and enumerate every allowed next pair of labels, with the exact remaining counts. Distinct rows and plus columns, with closure exactly at length \(3D+k\), are necessary and sufficient; the minus incidences give the same column set by the transition equation. There is no geometric row-span pruning. The implementation asserts there is no artificial visit-cap abort.

The exact completed no-witness sweeps were:
| \(a,b\) | \(k\) | Canceled multisets | DFS visits |
|---|---:|---:|---:|
| 1,2 | 3 | 5 | 13,283 |
| 2,1 | 3 | 5 | 7,958 |
| 2,1 | 4 | 15 | 124,164 |
| 4,1, independent corroboration | 3 | 5 | 597,239 |

The \((2,1),k=3\) exclusion is also already implied by the [published asymmetric radius-three census](https://github.com/Sodelin/Research-Commons/blob/b84bc4d1dff66e3e5905b9f4f946892f27f58b04/research/2026-12-10-proofbridge-noncentral-annulus-and-weighted-support/asymmetric-third-extra-and-sparse.md). Literal upper witnesses, using their actual integer offset labels, are
```
(1,2): (3,1)(3,2)^2(0,5)(0,2)(1,2)(0,2)(1,5)(3,2)^2(5,2)^2(3,1).
(2,1): (0,2)(0,1)^3(4,0)(3,1)(2,1)(3,2)(3,1)(2,1)(4,1)(0,1)(0,4)^2.
(4,1): (0,4)(0,1)^4(6,1)(5,1)^2(4,1)(0,1)^2(6,1)(4,1)(0,1)^2(5,1)(0,6)^2(0,4).
```
They have row counts 13, 14, 19, respectively; the checker tests closure, every literal row/column, and all signed counts.

Native exact replay additionally checks 357 representative cases of the two all-\(b\) witness words. The universal word families are hand-certified; small lower budgets use exact finite enumerations and are not full Lean claims.

## Proof dependencies

The [immutable paired-crossing base and saturation lower bound](https://github.com/Sodelin/Research-Commons/blob/3a232cf4c52e8d824a2ffc9f2b2a800249210d9d/research/2026-12-10-proofbridge-generic-moment-thresholds-and-five-offset-cycles/five-offset-winding-three.md), the adjacent [low-gap families](cycles-low-gaps.md), and the [all-length sparse-ray certificates](cycles-three-rays.md) together cover the stated gap pairs. The existing (2,1) winding-two exception is documented in the [radius-three census](https://github.com/Sodelin/Research-Commons/blob/b84bc4d1dff66e3e5905b9f4f946892f27f58b04/research/2026-12-10-proofbridge-noncentral-annulus-and-weighted-support/asymmetric-third-extra-and-sparse.md).
