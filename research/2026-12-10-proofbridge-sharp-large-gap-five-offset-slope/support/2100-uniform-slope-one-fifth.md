# Uniform one-fifth excess slope from joint reservation and up slots

For integers a≥2 and m≥2 with D=a+1 and T=a+2, any simple connected alternating bipartite cycle on {0,1,a,D,T} with signed profile (am,−Dm,0,m,0) and N selected rows satisfies
$$
N\ge(a+2)m-1+\left\lceil\frac{m-1}{5}\right\rceil .
$$
The stronger separated form is
$$
m-1\le 5(k-C)+5(z+g)+\ell,
$$
where k=N−Dm, C is the matched a/T crossing count, z and ℓ are the numbers of disk and negative essential smoothing components, and g is the smoothing-graph cycle rank. The proof is hand combinatorics. It does not assert sharpness, a full Lean proof, an exact minimum formula or an upper bound.

This addendum uses the orientation, definitions and local geometry of proofbridge-2026-12-10-2045-five-offset-uniform-slope-one-sixth.md (SHA-256 45233b7b873d8e6fb6409053d1b9fab19a1278ff5d9e9c974004cd30a1ecfb13), and the backward demand injection, weak two-up center lemma, and joint disk/parallel error count established in proofbridge-2026-12-10-2100-five-offset-uniform-slope-three-sixteenths.md (SHA-256 f0d723199d8ba6b5110d752d51a5e53dc22b1a0591f6afe6bcc15027a6753c09). Only the new local reservation cost replaces that note's separate J and u_e mark estimates. No finite search is used.

## Count the port used by each reserved mark

Retain x=k−C, y=C−m+1=z+g+2ℓ, s_a=c_a−C/2, s_T=c_T−C/2, and X=c₀+c₁+c_D+2s_a=x+s_a−s_T. The X-marks are original anomalous ordinary-label incidences and all unmatched a; distinguish them from t_− unmatched negative T and τ unmatched positive T, with t_−+τ=2s_T.

Recall that every *certifiable* ++ is a singleton crossing between positive essentials, with a higher endpoint touching no disk or essential parallel class. The backward injection assigns either one strong original incidence at its higher endpoint, or the unmatched −T after the lower plus-D; in the latter case the ++ is declared a demand. All assigned incidences are distinct. At an essential vertex v write r_X(v),r_−(v) for the numbers of its assigned X and −T tokens, and d(v) for its good-up degree counting only up links to essentials whose full parallel class has size one. Then
$$
d(v)+r_X(v)+r_-(v)\le2,\qquad r_X(v)\le1.
$$
Indeed the only essential directions are to the nearest lower and nearest higher essential. The edges involved here are all singleton classes. A token chosen at the higher endpoint takes its left ++ slot (at most one such choice). A demanded −T at the lower endpoint takes the right ++ slot (at most one such demand). A good essential up occupies its own singleton slot, which cannot be either of those ++ links. This accounts for all assigned tokens; disks and negative essentials in fact receive none, since both endpoints of a certifiable ++ are positive essentials.

At v let X_v,t_−v,t_+v count its actual marks in those categories. The following pointwise estimates charge r_X+r_−+d/2.

* If X_v≥1, the slot inequality gives r_X+d/2≤1+r_X/2≤3X_v/2. Independently r_−≤t_−v.
* At a positive essential with X_v=0 and t_−v≥1, local good-up support can only be +T; a negative T is not an eligible adjacent up support. Thus if d>0 then t_+v≥1. For d≤1, r_−+d/2≤t_−v+t_+v/2 follows directly. For d=2, r_−=0 and d/2=1≤t_−v.
* A remaining positive essential has no strong original incidence and cannot carry any assigned token. If d>0 then it is weak and carries a positive T mark. If d≤1 then d/2≤t_+v/2. If d=2 it is one of the R weak vertices with two good essential ups; it is charged an extra half. As proved in the three-sixteenths note, such a weak vertex must touch a disk.
* A negative essential with no X marks contributes at most one through d/2, covered by ℓ. It carries no assigned token; the other negative essentials were already covered by the first case.

Summing on essential vertices, and overcounting the mark totals by the global X,t_−,τ where needed, yields
$$
p_\mathrm{cert}+u_e\le 3X/2+t_-+\tau/2+\ell+R/2,
$$
where p_cert counts the certifiable ++ and u_e counts the good essential-to-essential ups. The identity for the up sum is u_e=Σ_v d(v)/2.

## Complete the crossing count

Use exactly the joint error budget of the three-sixteenths proof. It covers the remaining ++/up links *together* and also absorbs R/2, using the crossing links of essential parallel classes and disk bands. Each parallel essential class of size j is charged at most j+1≤3(j−1) (the disjoint ++/up subset plus at most one noncertifiable base-upper endpoint). Each disk band has at most two boundary corrections: a base-upper ++ target or a weak two-good-up half-charge, disjoint types because their left essential slots differ. The one-disk case with correction >1 and both boundary essentials touched has the direct left singleton of the higher boundary, which contributes one extra independent rank in that band. The resulting joint error is at most 3(z+g), apart from at most ℓ negative singleton ++. No class, band or endpoint allowance from the three-sixteenths proof was tightened or assumed away in this addendum. Hence
$$
p+u\le 3X/2+t_-+\tau/2+3(z+g)+2\ell .
$$
Matched positive T edges are the p same-plus and u up crossings, so c_T=p+u+τ=C/2+s_T. Therefore
$$
C/2\le 3X/2+s_T+\tau/2+3(z+g)+2\ell
     \le 2x+s_a+3(z+g)+2\ell .
$$
Here τ≤2s_T and s_a+s_T≤x. Average this with the prior histogram-sensitive consequence C/2≤3x−s_a+3(z+g)+ℓ proved in the one-sixth note. This gives C≤5x+6(z+g)+3ℓ. Finally C=m−1+y and y=z+g+2ℓ, so
$$
m-1\le5x+5(z+g)+\ell\le5(x+y).
$$
Add Dm after taking the ceiling, using x+y=k−m+1. In particular the additive coefficient 1/5 holds even on the minimal-crossing branch C=m−1, where the disk/rank terms vanish.
