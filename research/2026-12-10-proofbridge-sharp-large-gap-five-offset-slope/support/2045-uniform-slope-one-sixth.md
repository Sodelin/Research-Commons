# Uniform one-sixth excess lower slope for the adjacent five-offset ray

For all integers a≥2 and m≥2, set D=a+1 and T=a+2. Every simple connected alternating bipartite cycle with signed profile (am,−Dm,0,m,0) on offsets {0,1,a,D,T} and selected row count N satisfies
$$
N\ge (a+2)m-1+\left\lceil\frac{m-1}{6}\right\rceil .
$$
In particular, at each fixed a the asymptotic lower slope in m is at least a+2+1/6, replacing a+2+1/12. The proof is by hand. It is not a sharpness, exact minimum, or full Lean claim. The stronger separated inequality is **m−1≤6(k−C)+5(C−m+1)**, where k=N−Dm and C is the number of matched a/T crossings. The same proof gives explicit coefficients for the full histogram and the smoothing degrees.

## Geometry and budget notation

Use proofbridge-2026-12-10-1600-paired-crossing-five-offset-README.md for the paired-crossing annular drawing. Every crossing pairs T at row R(i,j) with a at row R(i,j+1), with both selected incidences unique. In one crossing cell write R0,R1 for the T and a rows and C0,C1 for the a and T columns. The four local oriented smoothings are:
* ++: R0→C0 and R1→C1; −−: C0→R0 and C1→R1 (offset D).
* Up: R0→R1 and C0→C1; down: R1→R0 and C1→C0.

The embedded smoothed circles have degrees +1,0,−1. Let z count disks (zero), ℓ count negative essentials, and r count all circles. Their degrees add to m, so r=m+z+2ℓ. The crossing incidence graph H is connected by undoing all the smoothings. It has no loops: the local corridor joining the two same-direction arms lies on the left of one arm and the right of the other. A single oriented simple circle would have to place this corridor in both its disjoint complementary sides. Parallel links are possible. Any essential-essential link joins consecutive essentials in annular nesting (regardless of their orientations). Disk-disk links can only join disks in the same band between the essentials, and a disk-essential link can only reach one of that band's at most two boundary essentials. Each restriction follows from an intervening essential separating the two local arms.

A positive essential has the higher annular side on its left. At a ++ between essential neighbors the higher positive essential is the upper-row arm; at a down the lower positive essential is the RR arm. For −− between positive essentials, orienting a link from upper-row arm to lower-row arm gives the increasing annular nesting direction. These directions can be read in the same local corridor, whose two ++ arms run east, −− arms west, down arms south with RR to their west. See also proofbridge-2026-12-10-1930-five-offset-annular-path-two-C5-prunes.md.

Write c_s for canceled-pair counts at offset s, C for crossing count, and g=C−r+1 for the rank of H. Because C≥m−1 by smoothing and C≤2min(c_a,c_T)≤k, set the nonnegative numbers
$$
x=k-C,quad y=C-m+1,quad y=g+z+2\ell,quad s_a=c_a-C/2,quad s_T=c_T-C/2 .
$$
Here s_a+s_T≤x, and the unmatched a and T counts are 2s_a and 2s_T. Let τ be the number of positive unmatched T and t_−=2s_T−τ the negative unmatched T count. Original anomalous ordinary-label marked incidences are −0, +1, −D, in number c₀+c₁+c_D=x−s_a−s_T.

A *strong* vertex of H is any constituent of nonpositive annular degree or one carrying an anomalous ordinary-label incidence, an unmatched a of either sign, or an unmatched negative T. A *weak* vertex is a positive essential carrying one or more positive unmatched T and no strong incidence. The marked vertices are exactly strong or weak; all others are unmarked. Let B be the number of strong vertices. Then
$$
B\le x+s_a-s_T+t_-+z+\ell .
$$
Indeed count the anomalous ordinary-label incidences, 2s_a unmatched a's, t_− negative T's, and the z+ℓ nonpositive-degree constituents. This is just an upper bound; vertices can carry multiple such resources.

## Three local facts

**Weak-only −− source obstruction.** Suppose a positive essential has no mixed links, carries only positive T marks or no marks, has at least one upper −− port, and has no lower −− port. At an upper minus-D row w, the entering column is w+D. Its precursor cannot be +D from w, which would close a null two-edge return. Nor can it be original +T from w−1: that is exactly the original negative T edge already matched at this upper port, so the original cycle would use the same edge twice with reversed signs. No other nonordinary positive type or mixed port is available. Thus the column w+D must be entered by +0 from row w+D.

Now leave w. Outgoing +D is the same impossible two-edge return. If it takes +0, the following −1 would reach the lower mate w−1 on the other constituent. The only remaining negative edge is minus D, which decreases the row to another upper port w−D. If w instead takes +T, a following minus D to w+1 would violate the forced +0 entering its minus-D column just proved. A following −1 reaches w+D and then the forced +0 into the column w+D, closing the null four-edge circle back to w. Thus the only possible walk strictly decreases upper-port rows in a finite circle forever, a contradiction. No restriction on the number of +T marks was needed. Also a weak singleton with no mixed or −− ports is impossible: its horizontal degree +1 and its positive T mark force exactly one +T and no plus-D arc; then there is no crossing at all incident to it, contradicting connected H with r≥m≥2.

**Good up support.** Call an up *good* if its class of parallel links has size one, and *bad* otherwise. A good up's immediate same-direction vertical continuation would imply another up between the same pair (the companion arms continue together). Its immediate opposite-direction continuation would reverse the same original crossed pair and is impossible. The competing +D/−D incidence at either arm is occupied by its companion. Without an immediately adjacent original exceptional support, the ordinary +0/−1 incidences force a null triangle. More explicitly, at an RR up the eligible supports are incoming −a,−0 or outgoing +T,+1; at a CC up they are incoming +T,+1 or outgoing −a,−0. The other a/T signs would reverse selected old edges. Thus every good-up endpoint is marked: either the described mark is present, or the ordinary triangle is a disk. See the geometry in proofbridge-2026-12-10-2000-five-offset-gap13-exact-README.md.

**Rigid upper ++ demand.** A positive essential unmarked exterior leaf with only its unique ++ upper port has row interval [q,q+a], where q is its upper ++ row, as its sole plus D followed by minus 1 makes one +a row step and all other steps are −1. It cannot be the lower ++ arm: its own interval would contain the row of the upper mate. An unmarked positive essential with just one lower-neighbor ++ and one higher-neighbor down has the same interval: it is upper ++ and RR down, and that down is an additional unit decrement. In either situation the lower partner's plus-D arrives at column q+a. Next −1, −a or −0 enters the rigid interval, and minus D forms a two-edge disk. Neither CC mixed continuation is available: CC up would enter the already occupied upper plus-D column, and CC down would require the outgoing RR incidence at the already occupied lower plus-D row. Thus the partner there must use unmatched −T, or it is the exact two-edge ±D disk. These are the same local interval checks as proofbridge-2026-12-10-1800-five-offset-even-saturation-obstruction-final.md and proofbridge-2026-12-10-1930-five-offset-annular-down-rigid-screen-README.md. Different demands at different ++ links cannot share a −T edge, since each such edge follows the lower plus-D arc at a single column. An exact ±D disk supports at most one demand since it has just one +D.

## Skeleton counts and combined defect charges

Let G be the graph of good ups on marked vertices, including isolated marks. Let u_g be its edge count, g_G its rank, and U the number of weak vertices incident to a good up. In particular U≤τ. Let b count bad ups, and b_c count parallel classes containing a bad up. Let g_B be the rank of the union of full parallel classes of multiplicity at least two; g_B≤g. For each class of size j≥2, its j−1 parallel differences are independent, and classes have edge-disjoint supports.

Keep all marked vertices and all links except ++ as the skeleton, with S components and rank g_s. It contains the cycle space of G and, independently on disjoint edge supports, the q−1 differences of the q≥1 bad ups within each class that contains them. Thus
$$
g_s\ge g_G+b-b_c.
$$
Every skeleton block containing a strong vertex or a good-up edge charges a distinct component of G other than isolated weak vertices. There are exactly B+U−u_g+g_G such components of G. Call the other skeleton blocks *residual*. A residual block consists entirely of positive essentials and contains no good-up edge.

For each residual block select its least essential in annular nesting. No block can be an isolated weak vertex by the singleton argument above, and an unmarked vertex with no retained links is not in the skeleton. Let R_z count the chosen minima touched by any disk link, and R_B the chosen minima touched by any parallel class. A minimum not counted by either has only one possible link to each adjacent essential, no link to a disk, and no link to any other vertex. Its right link must be retained in the skeleton and is the first link of its block: it cannot have an internal left link by being the least essential, and the block is nontrivial. If it is −−, the minimum has an upper −− port and no lower −− port or mixed incidence, impossible by the source rule. It cannot be up, since with no parallel it would be good. Thus the right link is down.

There is at most one residual block with its selected minimum the globally lowest essential. Every other such undamaged minimum has an actual link to its previous essential: without this direct link or a disk neighbor, all essential circles below it, together with the disks in the band immediately below and all further lower bands, would be separated in H from the rest. The left link is necessarily ++ since it is not within the residual block. The minimum then has precisely a left ++ and a right RR down. It cannot carry even one positive T mark: the left plus-D already uses all horizontal degree +1, and RR down has no horizontal step. So this is the rigid unmarked interval, and its left lower partner is essential, not a disk. It forces a negative unmatched T, with a distinct demand at each such minimum.

Let E count vertices outside the skeleton. They are unmarked positive essentials with exactly one plus D, so connectedness makes them exterior ++ leaves of the rigid type. The skeleton is nonempty, since otherwise H would be two ++ leaves, each of which would have to be the upper arm. Each exterior requires a negative unmatched T or the exact ±D disk. Denote the disk-supported exteriors by E_z. Negative-T demands from exteriors and undamaged residual minima are all distinct: each uses the lower partner of a different ++ link (the designated demanding vertices are all different upper arms). This gives
$$
S+E-1\le B+U-u_g+g_G+R_z+E_z+R_B+t_-.
$$
The subtracted one accounts for the possible globally lowest exceptional residual block.

Two combined charges are sharper than treating these defects separately.

* **Disks:** any disk touches at most two essential vertices (its band boundaries), hence at most two residual minima. If it supports an exterior, it is precisely an exact two-edge ±D disk. Its one plus-D arc is at that exterior's ++ link; its only other possible link is −− and hence lies in the skeleton connecting the other endpoint to a strong vertex (the disk). That other endpoint cannot be a residual minimum. The exterior itself is outside the skeleton. Such a disk touches zero residual minima and supplies at most one exterior. Therefore R_z+E_z≤2z.
* **Parallel classes:** if a class contains a retained (non-++) link, its two endpoints belong to the same skeleton block, hence at most one can be a residual minimum. If it contains a bad up, charge one for b_c as well; total still at most two. If a class consists of ++ links it has at most two endpoint minima and contributes nothing to b_c. Summing and charging each class's rank j−1≥1, even with repeated endpoints, gives R_B+b_c≤2g_B.

## Conclusion

Contract a spanning forest of the skeleton and delete its remaining skeleton edges, but keep every ++ link, even if it becomes a loop. If p is the ++ count, then p=S+E−1+g−g_s. All matched positive T edges are exactly the p ++ plus the u_g+b ups, so c_T=p+u_g+b+τ. Substitute the skeleton estimates and g_s≥g_G+b−b_c:
$$
c_T\le B+U+R_z+E_z+R_B+t_-+g+b_c+\tau .
$$
Since c_T=C/2+s_T and t_-+τ=2s_T, the combined disk and class bounds give
$$
C/2\le B+U+2z+2g_B+g+s_T .
$$
Now B+U≤x+s_a-s_T+t_-+z+ℓ+τ=x+s_a+s_T+z+ℓ. Therefore
$$
C/2\le x+s_a+2s_T+3z+\ell+3g
\le 3x+3y ,
$$
using s_a+s_T≤x and y=g+z+2ℓ. Subtracting y from twice the first bound on C/2 gives the finer histogram-sensitive form
$
m-1\le 2x+2s_a+4s_T+5(z+g)\le 6x+5y.
$
Here negative essential constituents do not contribute to the first right-hand side. Equivalently the first budget uses coefficients 2 per anomalous ordinary cancellation pair, 4 per unit of s_a, and 6 per unit of s_T. Finally x+y=k−m+1 is an integer, and m−1≤6(x+y) implies the row bound after taking the ceiling and adding Dm. No finite search is used. The same separated inequality yields k≥m−1+ceil((m−1)/6) already in the minimal-crossing case C=m−1, with all exceptional disk/parallel charges absent.
