# Exact two-++ one-negative-a essential chart

This is a local shape theorem for the adjacent a≥2 five-offset annulus. It applies to a smoothed positive essential with exactly two ++ crossing ports (one lower and one upper is the relevant interior case), one original unmatched −a incidence, and no other marked incidence or crossing port. Its remaining arrows are ordinary +0/−1 and original +D, where D=a+1. Horizontal degree +1 forces **zero** original +D: its two crossed plus Ds and one −a already have net horizontal degree one.

Any such constituent is exactly the following row-cycle word, up to integer translation and cyclic start:
$$
(+a),\quad (-1)^i,\quad (+a),\quad (-1)^j,\quad (-a),\quad (-1)^k,
\qquad i\ge0,\quad j\ge1,\quad k\ge2,\quad i+j+k=a.
$$
The two tagged plus-D arcs may be assigned to the two +a transitions in either order, subject to eventual matching with other constituents. This is a local circle classification, not sufficiency for a connected original cycle.

Indeed, if the −a incidence followed a +D, its row-to-row step would be +1. The remaining nonunit positive transition would be one +a, and all other transitions −1. At least one of the two cyclic neighbors of +1 is then −1, causing a repeated row. Thus −a follows +0, giving its sole −a step. The two plus Ds then each follow with −1, yielding two +a steps, and the row-balance equation requires exactly a ordinary −1 transitions. Start at the +a step first encountered after the unique −a and its ordinary tail, and normalize its source row to 0. The displayed word is the only possible cyclic pattern.

The exact occupied row set consists of the three disjoint interval pieces [0,k], [a−i,a], [a+k,2a−i]; the first includes the initial row, which is repeated only at closure. Their disjointness is precisely j>0,k>0, given i+j+k=a. The occupied column set is the union of [1,k], [a−i+1,a], [a+k,2a−i], and the two tagged columns a+1 and 2a+1−i (the second interval is empty for i=0). The −a incidence goes from column a+k to row k. These column pieces are disjoint precisely when also k≠1, since a+1 coincides with the start of the third interval at k=1. For the stated inequalities the literal prescribed sequence therefore has all rows and columns distinct; its horizontal degree is +1, proving sufficiency locally.

There are exactly binomial(a−1,2) normalized unlabelled shapes for a≥3, none for a=2. With a left upper versus right lower ++ tag, the T-row anchor difference right minus left is 1±(a−i); in particular |a−i|≥3. With explicit masks and either assignment of the two tags, this replaces a general constituent search by O(a²) simple parametrized cases. Several expensive C8/r9 excess-ten partial records at gap32 contain three such consecutive marked constituents. This chart does not itself show those records globally incompatible.
