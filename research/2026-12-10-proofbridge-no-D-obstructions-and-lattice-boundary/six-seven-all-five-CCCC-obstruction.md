# Four five-line views of type CCCC are impossible in weighted 6:7

Nolan Downard and Dot, December 10, 2026.

**Claim.** A planar signed atomic measure on six positive and seven negative distinct centers, with arbitrary positive absolute atom weights, cannot vanish under four different five-line views all of type C (one \(2{:}1\) and one \(1{:}3\) exceptional block). This is independent of convex separation. It excludes only this all-five profile, not general weighted \(6{:}7\).

Write \(\delta\) for the signed count by absolute mass tier and \(s_0=-\delta\). Let \(k\) be the positive count of \(\delta\); \(1\le k\le3\), since the C exceptional groups have three positive labels and total masses agree. Translate to make the unweighted signed position sum zero (total signed count is minus one), and let \(M\) be the linear map from projection forms to vectors of tier signed first moments. In each view, write \(p=e_a+e_b-e_{a+b}\) for its reverse \(2{:}1\) split vector. Its \(1{:}3\) count is \(-s_0-p\), so \(s_0+p\) has signed sizes \((3,1)\) (its lone negative entry has strictly greater mass than each positive entry). If the compound projected value is \(v\), the reverse group's projected value is \(2v\), by summing the signed moments over tiers. Thus \(v\ne0\) and \(M(\ell)=v(p-s_0)\); this is nonzero since \(p=s_0\) would give \(p+s_0=2p\) of sizes \((4,2)\).

## Rank one

All split vectors are on the affine line through \(s_0\) in the image direction. There are at most two different vectors by no-three-collinear. If two are \(p_1,p_2\), then \(s_0=p_1+\alpha(p_2-p_1)\), with \(\alpha\) integral: their difference has a unit coordinate at the greater heavy weight when heavies differ, or a unit light coefficient at equal heavy (distinct same-sum pairs have disjoint support and cannot both be doubled). Also \(\alpha\ne0,1\), since \(s_0\) equal to one of those splits would give compound count twice it.

If the heavy masses are the same, the compound vector \(s_0+p_1\) has coordinate \(-2\) there, impossible. Otherwise label the heavies \(H_1<H_2\). The compound counts \(s_0+p_1,\ s_0+p_2\) at \(H_2\) are \(-\alpha,\ -(\alpha+1)\); both at least minus one forces \(\alpha\le0\), hence \(\alpha\le-1\). At \(H_1\) the vector \(p_1\) has minus one and \(p_2\) has a nonnegative coefficient, so \(s_0+p_1\) there has value \(-2+\alpha(p_2(H_1)+1)\le-3\), again impossible.

Thus all C views use a single \(p\). Rank one now means \(M(\ell)=\ell(U)(p-s_0)\) for a point \(U\), so all four compound lines go through \(U\). Their twelve negative-light incidences need at least nine labels: only the one center at \(U\) can appear more than once, at most four times. There are just seven negatives. Contradiction.

## Rank two

The four normalized moments in four distinct directions give four distinct split vectors in one affine plane through \(s_0\). If \(k=1\), \(s_0\) itself is a fifth split (mass balance and signed sizes \(2,1\)); it differs from all four C reverse vectors because \(s_0+p\) cannot equal \(2p\). A plane has at most four splits by the four-split plane lemma in the all-B proof, contradiction. For \(k=2,3\), that lemma describes four co-planar splits by two reassociations of the same three leaf weights:
\[
U=T(a,b),\quad V=T(a,c),\quad X=T(a+b,c),\quad Y=T(a+c,b),\quad U+X=V+Y,\quad b\ne c .
\]
Write \(s_0=U+\alpha(V-U)+\beta(X-U)\). Its top-mass coordinate is \(-\beta\), so \(\beta\) is an integer. Because \(s_0+p\) has sizes \((3,1)\), the top-mass coordinates at bottom and top \(p\) constrain \(-\beta\in[0,3]\), i.e. \(-3\le\beta\le0\). A unit coefficient of \(V-U\) forces integer \(\alpha\), and at that coordinate \(|s_0+U|\le3,\ |2U|\le4,\ |X-U|\le3\) give \(|\alpha|\le16\). Only the seven equality patterns among \(a,b,c,a+b,a+c,a+b+c\) can matter (listed and proved in the all-B note). The replay tests the 924 exact cells in these ranges, with \(s_0\) of signed sizes \((3,2)\) or \((4,3)\) and each of its four \(p\)-sums of \((3,1)\). None passes. Rank zero is impossible by nonzero moment in every view.

**Replay:** `python -B six-seven-all-five-CCCC-plane-replay.py`, Python standard library, SHA-256 `60003c63ddb8cc78c381523747574a36f26fb09bcbb85539aaf0254fdf6b4a04`; exit zero. No Lean or arbitrary-measurable claim.
