# Uniform three-fourteenths excess slope: cross-support and smaller defect charges

For a≥2 and m≥2 integers, set D=a+1,T=a+2 and prescribe signed profile (am,−Dm,0,m,0) on offsets {0,1,a,D,T}. The row count N of any simple connected alternating bipartite cycle satisfies
$$
N\ge(a+2)m-1+\left\lceil\frac{3(m-1)}{14}\right\rceil .
$$
A stronger separate inequality is 3(m−1)≤14x+11(z+g)+4ℓ−6e, in the notation below. This is a hand proof, not a sharpness, exact minimum or full Lean claim.

Dependencies: the one-sixth proof proofbridge-2026-12-10-2045-five-offset-uniform-slope-one-sixth.md (SHA-256 45233b7b873d8e6fb6409053d1b9fab19a1278ff5d9e9c974004cd30a1ecfb13), backward matching and joint defect structure in proofbridge-2026-12-10-2100-five-offset-uniform-slope-three-sixteenths.md (SHA-256 f0d723199d8ba6b5110d752d51a5e53dc22b1a0591f6afe6bcc15027a6753c09), and joint per-vertex slot bounds in proofbridge-2026-12-10-2100-five-offset-uniform-slope-one-fifth.md (SHA-256 bceff129d75f6029bd2762ad9aa80581b270ec7009c7843d8a77cbe76b935776). The added steps are spelled out here.

Use k=N−Dm, C crossing count, x=k−C, y=C−m+1=z+g+2ℓ, where z counts disks, g is the crossing graph rank and ℓ counts negative essentials. With canceled pair counts c_t, set s_a=c_a−C/2, s_T=c_T−C/2, e=c₀+c₁+c_D=x−s_a−s_T, X=e+2s_a=x+s_a−s_T. The X incidences are original anomalous ordinary labels and unmatched a edges of either sign. Let τ and t_− count positive and negative unmatched T; τ+t_−=2s_T. A strong original incidence is an X incidence or unmatched −T. A weak vertex is a positive essential with just unmatched +T marks and no strong incidence. Essential neighbors have the same annular orientation whenever linked, as proved in the three-sixteenths note. A good up is an up whose full parallel class is a singleton.

As before the baseline result, here keeping the e slack, is
$$
C/2\le x+s_a+2s_T+3(z+g)+\ell
     =3x-s_a+3(z+g)+\ell-2e.\tag{1}
$$

## Lower cost for essential double classes and disk bands

The earlier certifiable ++ injection uses singleton ++ between positive essentials with regular higher vertex. A selected mark at the higher vertex uses its left ++ slot; a demand uses the lower vertex's right ++ slot. In addition, admit a singleton ++ at whose higher v there is no disk-touch, and whose right essential class consists of exactly two links, both in {++,up}. Such newly admitted v always has a strong original incidence:

* If its right class has any ++, then v has at least two plus D ports, no minus-D or negative long arc without a strong mark, and winding +1. This is impossible without a strong incidence.
* If both right edges are up, they both give CC up at v, since it is the lower nested positive essential. If v has no strong original incidence, its left ++ uses all horizontal degree, so it has no +T or other plus D; the only exceptional arcs are that ++ and the two CC ups. The two up arms must be consecutive, as without immediate CC continuation and without marks the ordinary incidences make the null triangle. Write this consecutive run as C(c)→C(c+1)→C(c+2). Its ordinary precursor is +0 from R(c) (competing +D source occupied by the RR companion). Its ordinary successor is −1 to R(c+1). That row cannot take +0 into the already used C(c+1), so takes v's left upper ++ plus D. Its row q=c+1 then forces the lower mate to be R(q−1)=R(c), already in v, contradiction.

The newly admitted higher vertex has no right singleton, so cannot supply any certifiable demand. It may choose any strong incidence without conflict; the old backward closure proof is unchanged at all other vertices. The chosen token at a new vertex is still assigned to its left slot. The per-vertex slot inequality d+r_X+r_−≤2 continues to hold, with d counting good essential ups only.

Now count remaining ++ and up links jointly as in the three-sixteenths proof. A parallel essential class of multiplicity j≥3 costs at most j+1≤2(j−1) (up/++ subset plus at most one affected lower vertex whose own left base ++ did not qualify). If j=2 and one link is not ++ or up, the same charge is at most two. If j=2 and both counted, any affected lower positive vertex with no disk is included by the new injection. If it touches a disk, assign the base-++ defect only to a disk band instead. Thus all essential parallel classes cost at most twice their difference ranks.

In a disk band use all q_b disk-touching edges as an upper budget for its disjoint ++/up subset, plus the left base ++ target corrections and the weak two-good-essential-up half-charges. The latter two types are disjoint at each essential boundary (left ++ versus left up). Hence correction at most two, each touched boundary contributing at most one. Write z_b for disks and g_b for the rank of the disk-edge graph in the band. If z_b≥3 then q_b+2≤z_b+3+g_b≤2z_b+g_b. For z_b=2, if the two boundaries are not connected in the disk-edge graph, or at most one is touched, then q_b≤z_b+g_b and q_b+2≤2z_b+g_b. If both are connected and correction is at most one, q_b+1≤2z_b+g_b. Otherwise the higher boundary contributes, so has its direct left singleton essential edge (either ++ or good up). Add that edge to the band subgraph; its endpoints were already connected, giving an extra rank. Then q_b+2≤2z_b+g_b^{aug}.

For z_b=1 and at most one boundary touched, q_b+correction≤2+g_b. If both boundaries are touched the graph is connected on three vertices and q_b=2+g_b:
* For q_b≥4, q_b+2≤2+2g_b.
* For q_b=3, correction≤1 costs at most 2+2g_b; if greater, the higher boundary's left singleton adds one rank as above.
* For q_b=2, if the higher boundary contributes its left singleton again adds rank, which suffices for total cost at most four. Otherwise correction≤1. If at least one of the two disk links is not ++ or up the count is at most two. If both are ++/up, this disk has a strong original incidence. Indeed without one, all horizontal contributions are nonnegative; degree zero eliminates original +D, +T marks and any ++ port. Both links would then be good ups with no support (each is the sole edge to its distinct essential neighbor). The first such up would make the whole disk its ordinary local triangle and leave no port for the second. Charge the possible extra one to one strong original incidence on this unique disk.

Augmentations only use singletons at distinct band interfaces. All band cycle spaces have disjoint edge supports and do not meet essential parallel difference supports. Thus the total disk/class error is at most 2(z+g), plus a cost of at most one strong original incidence on each of the last exceptional disks. These incidences are on disks, disjoint from all mark/slot counts on essentials. There are still at most ℓ negative-essential singleton ++ links. The weak two-essential-up half-charges have been absorbed in the disk totals.

## Loss among saturated reserved X incidences

Use the one-fifth joint mark counting before taking its weak and disk corrections. Let d(v) count good essential ups, r_X(v)≤1 and r_−(v) count reserved X and −T tokens; d+r_X+r_−≤2. At an essential with X_v≥1 (its actual X-mark count), the old bound of 1.5 X_v can be refined to
$$
r_X+d/2\le X_v+\tfrac12\mathbf 1_{\mathrm{sat}},
$$
where saturated means X_v=1, r_X=1, and d=1. Indeed r_X+d/2≤1.5 always; if X_v=1 and the saturation condition fails, this quantity is at most one. The −T token allowance remains r_−≤t_−v. No +T budget is used at X-bearing essentials. Let A be the number of these saturated vertices, L=X−A, and Q the number of positive unmatched T marks at X-bearing essentials. All other pointwise costs are as in one-fifth: positive essential with no X but with −T uses at most t_−v+t_+v/2; weak uses at most t_+v/2 plus possible disk half-charge; negatives without X cost at most ℓ in all. Pay the exceptional disk charges above from their X or −T marks, independently of essential incidences. This is covered by coefficient one on their X marks and coefficient one on their −T marks. Therefore after accounting for the remaining up/++ and absorbing the disk half-charges,
$$
p+u\le 3X/2-L/2+t_-+(\tau-Q)/2+2(z+g)+2\ell.\tag{2}
$$

A saturated vertex is positive because it has a reserved X mark. That reservation occupies its left singleton ++, so its good essential up is the right CC port. At most Q saturated vertices carry any positive T mark and at most e have an anomalous ordinary mark as sole X. For every other saturated vertex the sole X is an unmatched −a (positive a is not eligible support), and there is no positive T at this vertex. Its right CC-up must therefore use the outgoing −a. With T-row anchor r for this up, this unmatched −a is at row r+2. If the higher essential neighbor were weak, its RR arm would require outgoing positive T at r+1. The two proposed supports would cross one another by the paired a/T rule, contrary to their being unmatched. The higher essential is thus strong. If it has X, it is not saturated (its left slot is this good up and not a ++); otherwise it is positive and must carry a negative unmatched T. Different such lower saturated vertices have different higher neighbors by essential order. Count the first kind by L, the second by t_−. This yields
$$
A\le Q+e+L+t_-,\qquad X=A+L\le2L+Q+e+t_- .\tag{3}
$$

## Arithmetic

c_T=p+u+τ=C/2+s_T. From (2), remembering e=x−s_a−s_T,
$$
C/2\le2x+s_a+2(z+g)+2\ell-\tfrac12(e+t_-+L+Q).
$$
By (3), e+t_−+L+Q≥(X+e)/2. Using X=e+2s_a gives
$$
C/2\le2x+s_a/2-e/2+2(z+g)+2\ell .
$$
Take two thirds of this bound and one third of (1). Then C/2≤(7/3)x+(7/3)(z+g)+(5/3)ℓ−e. Subtract y=z+g+2ℓ from twice this bound using C=m−1+y:
$$
3(m-1)\le14x+11(z+g)+4\ell-6e\le14(x+y).
$$
Using x+y=k−m+1 and adding Dm proves the claimed row bound. No finite search is involved.
