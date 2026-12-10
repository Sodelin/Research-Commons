# Paired-crossing low-gap completions

Let \(D=a+b\) and \(T=a+2b\), where \(a,b\) are coprime positive integers with \(a\ne b\). Use the exact five-offset menu \(\{0,a,b,D,T\}\), signed profile \((am,0,-Dm,bm,0)\) in this order, and one simple alternating cycle with row count \(N=Dm+k\). An ordered pair \((A,B)\) denotes plus label \(A\) at the current row and minus label \(B\) at its successor. This note uses the preceding paired-crossing result that \(m=2\) needs \(k\ge2\), and the separate winding-three saturation proof that \(m=3\) needs \(k\ge3\), for all permitted gaps.

## Winding two: exact for all gaps

The previous hand construction covered \(a\ge3\). The words below fill \(a=1,b\ge2\) and \(a=2,b\ge3\) odd at \(N=2D+2\). The remaining \((a,b)=(2,1)\) is the asymmetric target on the consecutive menu \(\{0,1,2,3,4\}\); [the already-published radius-three census](https://github.com/Sodelin/Research-Commons/blob/b84bc4d1dff66e3e5905b9f4f946892f27f58b04/research/2026-12-10-proofbridge-noncentral-annulus-and-weighted-support/asymmetric-third-extra-and-sparse.md) gives \(N=9=2D+3\). Thus the exact \(m=2\) minimum is \(2D+2\) except for that one previously certified \(2D+3\) case.

**\(a=1,\ b\ge3\).** From row zero, use
```
(D,a) (D,b)^2 (0,b)^2 (D,b)^(b−3) (a,b) (D,T) (D,b)^(b−1) (T,b).
```
The selected rows, in consecutive groups that absorb the adjacent run endpoints, are \(0\), the interval \([b,b+2]\), \(2\), the interval \([2-b,-1]\), \(-b\), and the interval \([-2b,-b-1]\). All are disjoint for \(b\ge3\), and the last transition returns to zero. Shift columns down by \(b\). The two exceptional negative destinations \(b,-2b\) change their columns to \(1,1-b\), both absent from the selected rows. All ordinary negative columns are their rows, so columns are also distinct. The plus labels have counts \(2\) at 0, \(2b\) at \(D\), and one at each of \(a,T\); the minus labels have \(2D\) at \(b\), and one at each of \(a,T\).

For \(a=1,b=2\), use \((D,a)(D,b)^2(0,T)(a,b)(0,b)(D,b)(T,b)\). Its selected rows in order are \(0,2,3,4,-1,-2,-4,-3\) and its columns are \(3,5,6,4,0,-2,-1,2\). This closes, has the same signed counts, and also attains \(2D+2\).

**\(a=2,\ b\ge3\) odd.** Use
```
(0,a) (0,b)^2 (D,b)^(b−1) (T,b) (D,b) (a,b) (D,b)^b (0,T).
```
Its selected rows are the nonpositive even progression \(-2b-2,-2b,\ldots,0\), the positive even progression \(2,4,\ldots,2b+2\), and the three odd rows \(-b-2,b-2,b\); they are all distinct. The exceptional negative destinations \(-2,0\) move to columns \(-b,b+2\) after subtracting \(b\). These two odd replacements are absent from the selected rows. The endpoint is zero, and label counts are \(4\) plus at 0, \(2b\) plus at \(D\), \(2D\) minus at \(b\), and one each sign at \(a,T\). This attains the floor plus two.

## Winding three: an alternate uniform word for \(a\ge3,\ b\ge2\)

The earlier upper construction covered \(a\ge5\), with no extra restriction on \(b\); the following different word extends exact \(N=3D+3\) to \(a=3,4,\ b\ge2\). It in fact works for every \(a\ge3,\ b\ge2\):
```
(0,a) (0,b)^a (D,b)^(b−1) (D,a) (D,b)^2 (a,b)
(0,b)^(a−2) (D,b)^(b−1) (T,b) (D,b) (0,b)^a (D,b)^(b−2) (a,b) (0,T).
```
Work in deck coordinates \(x=ai+bj\), with \(v=(b,-a)\) and canonical height \(1-a\le j\le0\). The step increments for the displayed labels are \((0,a)=(-1,0)\), \((0,b)=(0,-1)\), \((D,b)=(1,0)\), \((D,a)=(0,1)\), \((a,b)=(1,-1)\), \((T,b)=(1,1)\), and \((0,T)=(-1,-2)\).

After starting at the origin, the first downward run traverses column \(i=-1\) across the strip and wraps to \((-b-1,0)\). The right run ends at \((-2,0)\). The next two groups run from \((b-2,1-a)\) to \((b,1-a)\), and \((a,b)\) wraps to \((1,0)\). The next down and right runs end at \((1,2-a)\), then \((b,2-a)\). The T step goes to \((b+1,3-a)\) and the next right move to \((b+2,3-a)\). The full down run wraps from column \(b+2\) to column 2, eventually at \((2,3-a)\). The last right run ends at \((b,3-a)\), and the last two exceptional steps reach \((b+1,2-a)\) and close at zero. In the unreduced lift the endpoint is \(3v\).

The selected canonical row sets, grouped by height, are:
| Height | Horizontal indices |
|---|---|
| \(1-a\) | \(\{-1\}\cup[b-2,b]\cup\{b+2\}\) |
| \(2-a\), \(3-a\) | \(\{-1\}\cup[1,b+2]\) at each height |
| \(4-a,\ldots,0\), if nonempty | \(\{-1,1,2\}\) at each height |
| Also at height 0 | \([-b-1,-2]\cup\{0\}\) |
Every listed group is swept by exactly the corresponding part of the word, and it has \(3(a+b)+3\) entries in total. The sets at each height are disjoint for \(b\ge2\); in particular the fourth row of the table also applies when \(3-a=0\). The canonical strip has no deck identifications between distinct representatives.

The changed negative destinations (subtracting \(b\) from columns) are \((-1,0)\), \((b-2,1-a)\), and \((0,0)\). Their replacement columns are \((0,-1)\), \((-1,0)\) (after translating by the deck), and \((b+1,1-a)\), respectively. The middle is the first deleted destination and the other two are absent from the row table. Thus these replacements are distinct from each other and from ordinary shifted columns. The word has \(3a\) plus 0 labels, \(3b\) plus D labels, and \(3D\) minus \(b\) labels. It uses \(a\) twice and \(T\) once per sign, so the winding-three lower bound makes its \(k=3\) exact. No assertion on \(m\ge4\) or on additional \(m=3\) gaps is made.

The companion verifies local literal rows, columns, closure and signed counts on representative gaps. The word/row proofs make the families universal, with no full Lean claim.
