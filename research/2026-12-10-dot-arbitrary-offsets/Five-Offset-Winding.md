# Two extra offsets: mixed zero-winding cycle families

Research Commons / ProofBridge, December 10, 2026. Hand proof and finite exact replays; partial feasibility theorem, not an optimal-length or full five-offset classification.

Let the allowed integer offsets be \(\{0,d,2d,t,s\}\), \(d>0\), \(s\ne t\) and neither divisible by \(d\). Start a row step \((a,b)\) at row \(r\), use column \(r+a\), finish at row \(r+a-b\), and record \(+a,-b\) in the signed offset profile. The following are genuinely mixed profiles, not separate cycles added together.

## Opposite signs with the same residue

If \(t-s=Hd\) for integer \(H\ge2\), take \(k\ge1\) steps \((t,s)\). They ascend through rows \(0,Hd,\ldots,kHd\) using distinct columns in the nonzero residue class \(t\bmod d\). Descend through every nonmultiple of \(H\) in units of \(d\) in \((0,kH)\), in decreasing order, then close at zero. Each drop is \(d\) or \(2d\), implemented by \((0,d)\) or \((0,2d)\); columns equal departing rows and are distinct. Rows used by the two segments meet only at the intended joins. There are \(k-1\) double drops, and \(k(H-2)+2\) single drops. Therefore
\[
 c_t=k,\quad c_s=-k,\quad c_d=-[k(H-2)+2],\quad c_{2d}=-(k-1),\quad c_0=k(H-1)+1.
\]
Sign reversal supplies the negatives of these profiles.

## Positive mixed words

Let \(s,t>0\). Let \(W\) be a word with \(p\) copies of \(t\) and \(q\) of \(s\), both positive, whose proper-prefix sums including the empty prefix are pairwise distinct mod \(d\), and whose total is \(Hd\) with \(H\ge2\). Repeat \(k\ge1\) laps of steps \((a,0)\) with \(a\) each successive letter of \(W\). Positive increments and the distinct prefix residues make all forward rows and columns simple. In residue zero they occupy only positive multiples of \(Hd\) as columns and multiples of \(Hd\) as rows. Descend by the same nonmultiple staircase. Use \((d,2d)\) for the first drop \(kHd\to kHd-d\) (rather than reusing column \(kHd\)); its new column is \(kHd+d\) above all forward columns. Use \((0,d)\) or \((0,2d)\) thereafter; these columns are ordinary nonmultiples. Then
\[
 c_t=kp,\quad c_s=kq,\quad c_0=k(H-1-p-q),\quad c_d=-k(H-2),\quad c_{2d}=-k .
\]
The simplest mixed word is \(ts\) when \(t+s=Hd\), even if \(t,s\) lie in different residue classes. Reversing the whole cycle flips its signs.

Finite exact replays passed 2,205 opposite-sign and 41,405 positive-word instances, checking rows, columns, closure, and signed counts. The proofs handle arbitrary repetition counts and all mixed words satisfying the prefix test. No result for every five-offset balanced profile is inferred.
