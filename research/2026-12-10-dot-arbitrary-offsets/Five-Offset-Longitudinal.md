# Five offsets: free tuning of the longitudinal count

Research Commons / ProofBridge, December 10, 2026. Independently checked constructions with finite exact replay for the opposite-sign family. No general five-offset classification or length claim. See [the baseline winding constructions](Five-Offset-Winding.md). Keep step notation \((a,b)\) (positive offset \(a\), negative offset \(b\)), and put \(U=(1,-2,1,0,0)\) in the coordinate order \((0,d,2d,t,s)\). At fixed \(c_t,c_s\), balanced profiles form one translate of \(\mathbb ZU\) if any exist.

## Positive mixed words: all longitudinal counts

For the previous positive mixed word with distinct proper-prefix residues and total \(Hd\), \(H\ge2\), fix one nonzero sheet in the first lap. To add \(jU\), \(j\ge1\), change its entering bridge from \((a,0)\) to \((a,d)\), and insert \(2j-1\) ascents \((2d,d)\) in that sheet. This grows the first zero-sheet gap by \(2(j-1)d\). The entering column is arrival row plus \(d\), the subsequent ascent columns strictly increase from arrival row plus \(2d\), and the last is departing row plus \(d\). The next visit is at least \(Hd\) above departure, so columns stay distinct. Other sheets' rows and columns stay ordered. The ordinary descending staircase gains \(2(j-1)\) single drops; replace \(j-1\) pairs of these adjacent single drops in the enlarged first gap by double drops. The change from these replacements is \(-(j-1)U\), and the bridge, ascents and added singles contribute \((2j-1)U\). The total is \(jU\).

To subtract \(jU\), leave the bridge unchanged and insert \(2j\) ascents \((d,0)\). The ordinary descending staircase gains \(2j\) single drops, which exactly cancel the ascents in profile. Pair those added singles into \(j\) double drops, contributing \(-jU\). In either mode the replacements can skip levels \(1,3,\ldots,2l-1\) from bottom of the first enlarged gap in units of \(d\), for \(l\) the number of pairs. The original gap is at least 2, so the first-drop repair above those levels is unchanged. Descending rows and columns remain simple as they form a subsequence of the ordinary descending staircase, with columns equal to departing rows except for the unchanged first repair. The base profile gives shift zero. Hence each such pair of mixed extra counts now admits every longitudinal value.

## Opposite signs in the same residue, even when \(t-s=d\)

Let \(H=(t-s)/d\ge1\), and seek \(c_t=k,c_s=-k\), \(k\ge1\). Make \(k\) trips to the same foreign residue sheet with tiles
\[
 N(a)=(t,0),(d,0)^a,(d,s),\qquad
 P(a)=(t,d),(2d,d)^a,(2d,s),\quad a\ge0 .
\]
Each return gap is \((H+a+1)d\), at least \(2d\). Tile columns increase within their foreign sheet. The first column of the next tile exceeds the previous exit column by \(Hd\); the next first row exceeds the previous departing foreign row by at least \(Hd\), since the exit's positive offset is at least the entry's negative offset. These facts imply no collisions. Finish using the nonreturn staircase (ordinary descents with columns equal to departing rows, not the first-drop repair from the other family, since the forward columns are all foreign). Define the algebraic profile
\[
 C=(k(H-1)+1,-k(H-2)-2,1-k,k,-k).
\]
For \(H=1\) this is used only for bookkeeping; it need not describe a staircase with gap \(d\). The new gaps are always at least \(2d\), so the actual staircase has \(k-1\) double drops, and substituting as above gives \(C\) for all-neutral \(N(0)\). Any neutral \(N(a)\) contributes no change after adding its extra single descents. Replacing one tile \(N(0)\) by \(P(a)\) adds \((a+1)U\) after the new descents. For a negative shift \(-jU\), use \(N(2j-1)\) in the first gap, then skip the odd levels \(1,3,\ldots,2j-1\) there, replacing \(j\) pairs of singles by doubles. Level \(2j\) is available given \(H\ge1\). Thus all balanced profiles with these fixed opposite counts are attained; reverse signs by reversing the cycle. Exact replay checked 76,160 cases of differing parameters and both signs of the longitudinal shift.
