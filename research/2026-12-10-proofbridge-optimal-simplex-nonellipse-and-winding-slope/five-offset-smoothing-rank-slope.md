# Uniform slope improvement from smoothing-multigraph rank

Let a≥2 and m≥2 be integers and prescribe the signed profile (am,−(a+1)m,0,m,0) on {0,1,a,a+1,a+2}. If N is the number of rows of any simple connected alternating cycle with this profile, then

    N ≥ (a+2)m − 1 + ceil((m+1)/12).

In particular, for each fixed a the asymptotic lower slope is at least a+2+1/12. The bound is uniform in a and independent of parity; it does not assert the true slope or close winding six. This proof uses the annular paired-crossing drawing and the local arc geometry frozen in [the earlier annular drawing](https://github.com/Sodelin/Research-Commons/blob/99783bdbe15eca6ca581962f38939caed78a5b8e/research/2026-12-10-proofbridge-generic-moment-thresholds-and-five-offset-cycles/five-offset-winding-two.md) and [the local saturation arc analysis](https://github.com/Sodelin/Research-Commons/blob/99783bdbe15eca6ca581962f38939caed78a5b8e/research/2026-12-10-proofbridge-unrestricted-radial-even-windings-and-6555/even-saturation.md). Unlike the previous saturation proof, the incidence graph here need not be a tree.

## Crossings, marks, and bad up arcs

Write D=a+1, T=a+2. The number of cancellation pairs is k=N−Dm. Let C≥m−1 be the number of paired a/T crossings. Write c_a,c_T for cancellation counts at a,T. Each selected a/T edge crosses at most once, so C≤2min(c_a,c_T), and hence C≤k. Oriented smoothing gives r≥m simple annular components, of degrees −1,0,+1 summing to m. The undirected crossing multigraph H, with these components as vertices and one link per original crossing, is connected because undoing all smoothings reconnects the original cycle. Loops and parallel links are allowed. Its cycle rank is

    g=C−r+1.

Put x=k−C, y=C−m+1. All are nonnegative, g≤y, and r−m=y−g. If z is the number of contractible components, z≤r−m; the number of all components of degree other than +1 is also at most r−m, since r−m equals the number of disks plus twice the number of degree-minus-one components.

Mark any vertex carrying an unmatched a/T edge, an original −0, +1, or −D, or of degree other than +1. Let M be the number of marked vertices. Write s_a=c_a−C/2, s_T=c_T−C/2, both nonnegative (possibly half-integers) with s_a+s_T≤x. The unmatched a/T edge count is 2(s_a+s_T); the original anomalous ordinary-label edge count is c_0+c_1+c_D=x−s_a−s_T. Therefore

    M ≤ x+s_a+s_T+y−g.

A *bad* up link is a loop or is in a parallel class of at least two links (of any type). Let b be the number of bad up links, and u_g the number of other up links. Let B be the subgraph of all loops and all entire parallel classes of size ≥2; write g_B for its rank. Each class of size j≥2 contributes j−1 independent cycles supported on that class alone, and each loop contributes one. Supports for these class/loop cycle bases are edge-disjoint. Consequently b≤2g_B.

Let b_c count parallel classes with at least one bad up link, together with each individual bad up loop. Every such class contributes at least one to g_B, with disjoint cycle supports, so b_c≤g_B. All up links from any one class have the same endpoints and therefore lie in one skeleton component. Individual loops have the same property.

A good up link joins two marked vertices. To see this, neither of its arms can be immediately continued or preceded by an up arm of the same kind, since both companion arms would then also be consecutive in the lifted local picture, giving parallel links (or loops). Adjacent reverse down arms would reuse the same geometric crossed pair with reversed signs, impossible for a simple cycle. The competing ±D incidence is already used by the companion arm. Thus in the absence of local unmatched or ordinary anomalous support, the forced +0/−1 incidences close the arm's local null triangle and the component is a marked disk. Otherwise the support itself marks the component. These are precisely the local up checks of the cited proof; the tree property there was used only to exclude the parallel/loop situation, which we have now explicitly removed.

Let G be the good-up subgraph on the marked vertices, including isolated marks, and g_G its rank. So u_g≤M+g_G. No edge of G belongs to B, and cycle spaces on disjoint edge sets are independent in H even if vertices are shared. Thus g_G+g_B≤g. For the total u=u_g+b of up links this gives the useful bound

    u + b + b_c ≤ M+g_G+2b+b_c ≤ M+5g.

## Skeleton count without assuming acyclicity

Keep all same-minus and mixed links and all marked vertices as a skeleton; let S be its number of components and g_s its cycle rank. A skeleton component meeting a mark uses up one of at most M−u_g+g_G components of G. An unmarked skeleton component containing a mixed link must contain a down or bad up link (good up has marked endpoints); there are at most d+b_c such components, where d counts down links. We count bad-up classes rather than links since any such class occupies just one skeleton component.

Every remaining skeleton component is a nontrivial pure same-minus component without marks. Orient same-minus links from the upper row's component to the lower's. If such a vertex has an outgoing link it has an incoming link: at an upper port +D would make a null two-edge loop, +0 followed by −1 would go to the lower mate, and otherwise +0 followed by −D follows strictly decreasing physical rows until a lower port of this very component is reached. The hypothesis forbids any anomalous or mixed way out, and a winding-\(+1\) vertex cannot be the null loop. If the mate is in the same component the incoming link already exists. So following predecessors from any outgoing vertex in the pure component finds a directed cycle, possibly a loop. The cycle is edge-disjoint from G; pure components are disjoint from each other. There are at most g_s−g_G such components. Hence

    S ≤ M−u_g+d+b_c+g_s.

Every exterior vertex is an unmarked winding-\(+1\) annular component with negatives all 1 and positives 0,D. It has exactly one plus-D arc, and since H is connected with at least two vertices, it is a ++ leaf. The external leaf must be the upper port, since a lower port's contiguous row interval [q,q+a] contains the upper mate. At the partner lower column, −1 enters that leaf, an unmatched −a enters its upper row, extra −0 enters its first row after its +D, and a mixed CC arm conflicts with an already used CC/RR incidence. Thus its only options are a distinct unmatched −T edge or a −D returning to the lower row, forming a two-edge disk. Each such disk can accommodate only one external leaf. This is the upper-exterior-leaf analysis from the cited proof and uses no acyclicity at these ports. If E is the number of exterior vertices and t_- the number of unmatched negative T edges, then E≤t_-+z. The skeleton is nonempty: otherwise connectivity would force just two exterior leaves joined by one ++ link, contradictory because an external leaf must be upper.

If p counts ++ links, contraction of each skeleton component and removal of its internal cycle edges leaves S+E vertices, p edges and rank g−g_s. Thus p=S+E−1+g−g_s exactly. The preceding bounds imply

    p ≤ M−u_g+d+b_c+g−1+t_-+z.

## Arithmetic

Let t_+ be the number of unmatched positive T edges and b_+ the number of unmatched positive a edges. Counting positive matched edges at each label gives

    c_T=p+u+t_+,
    d=u+c_a−c_T−b_++t_+.

By the skeleton bound and the good/bad up rank bound,

    c_T ≤ M+u+b+b_c+(c_a−c_T)−b_++2t_++t_-+g−1+z
        ≤ 2M+5g+(s_a−s_T)+2t_++t_-+g−1+z.

Here 2t_++t_-≤4s_T because t_++t_-=2s_T, and z≤y−g. Substituting the mark bound gives

    C/2 + s_T ≤ 2x+3s_a+5s_T+3y+3g−1,
    C/2 ≤ 6x+3y+3g−1 ≤ 6x+6y−1,

since 3s_a+4s_T≤4x. Now C=m−1+y, so

    (m+1)/2 ≤ 6x+(11/2)y ≤ 6(x+y).

Finally x+y=k−m+1 is an integer, so k≥m−1+ceil((m+1)/12). This proves the row lower bound. All cycle-rank uses can be interpreted over the two-element field: a loop is one cycle basis vector, a multiplicity-j class has j−1 differences with a fixed representative, and disjoint edge supports are independent. No native search is used in the geometric proof. The separately checked Lean companion verifies only the final arithmetic and integer ceiling.
