# Uniform two-ninths excess slope via the second weak-support center loss

For a,m≥2 integers, let D=a+1,T=a+2. On {0,1,a,D,T} with signed profile (am,−Dm,0,m,0), every simple connected alternating bipartite cycle of row count N obeys
$$
N\ge (a+2)m-1+\left\lceil\frac{2(m-1)}9\right\rceil .
$$
The separated trace is 2(m−1)≤9x+8z+7g+3ℓ−3e, with x=k−C and the same excess, histogram and smoothing variables as below. This is a hand addendum, not a sharpness or full Lean claim. Independently audit both this note and its new predecessor before use.

Use proofbridge-2026-12-10-2100-five-offset-uniform-slope-three-fourteenths.md (SHA-256 34ec6e8db55a50a4d0c425751c0c313bc87feb68e8902e7d5720ec44f2d70569) for the extended injection, combined disk/class budget, cross-support loss and baseline. Its notation: x=k−C, y=C−m+1=z+g+2ℓ, e=c₀+c₁+c_D, s_a=c_a−C/2, s_T=c_T−C/2, X=e+2s_a=x+s_a−s_T. Let t_− and τ count unmatched negative and positive T. A saturated essential has X_v=1, one reserved X token, and d(v)=1 good essential up. Let A be their count, L=X−A, and Q count positive T incidences at X-bearing essentials. The prior result already proved X≤2L+Q+e+t_−.

## A second impossible thin center

A positive essential with two good essential ups, one unmatched −a as its entire marked inventory, and no disk link is impossible. The two good essential ups occupy both singleton neighbor interfaces; there are no other ports, hence no minus-D and no down. The positive essential has an RR arm toward the lower neighbor and a CC arm toward the higher neighbor. If its −a is C(w+a)→R(w), it must support RR as its incoming edge and CC as its outgoing edge. The only coordinates are therefore
$$
R(w+a-1)\xrightarrow{+0} C(w+a-1)\xrightarrow{\mathrm{CC\ up}} C(w+a)
\xrightarrow{-a} R(w)\xrightarrow{\mathrm{RR\ up}} R(w+1)
\xrightarrow{+0} C(w+1).
$$
The two displayed ordinary +0 edges are forced: their competing +D would occupy the companion arc, and there is no other support. If a>2, at the first R(w+a−1) the ordinary predecessor −1 would come from already used C(w+a), whose outgoing incidence is the −a in the displayed chain. There is no −D, no alternative original mark, and the sole RR lands at R(w+1), not this first row. Contradiction. If a=2, the same forced arcs form a closed directed circle on R(w+1), C(w+1), C(w+2), R(w): the RR closes at the first row. Its horizontal lift displacement is −1 (only the −a contributes horizontally), contrary to the supposed positive annular degree. This treats the coordinate coincidence explicitly.

## Use the unused X-vertex slot slack

For every essential with X_v≥1 keep the nonnegative slack from the predecessor's pointwise bound, rather than discarding it:
$$
S=\sum_{v:\ X_v\ge1}
       \left(X_v+\tfrac12\mathbf 1_{v\mathrm{\ saturated}}-
          (r_X(v)+d(v)/2)\right).
$$
The sum runs on essentials only. The new sum subtracts S from the previous joint p+u estimate (equation (2) of the predecessor), with its disk payments unchanged.

As previously shown, at most Q+e saturated vertices have any positive T mark or their sole X ordinary. Each other saturated vertex has sole −a and no positive T. Its right good CC-up cannot meet a weak essential (the required −a at row r+2 and its partner's +T at r+1 would themselves cross, so would not be unmatched). It instead meets a strong positive essential w, with distinct w for different such saturated vertices. The left up at w means r_X(w)=0, since reserved X marks use a left singleton ++.

For each such higher partner w, charge one of the following resources:
* If X_w=0, w is positive and strong, so charges one negative unmatched T.
* If X_w≥2 or d(w)=1 with X_w≥1, its own summand in S is at least 1/2, since r_X(w)=0 and d(w)≤2. Charge two units of this available half-slack, in the sense that the number of such partners is at most 2S.
* Otherwise X_w=1 and d(w)=2. If w has a negative or positive unmatched T, charge it to t_− or Q respectively. If it has no T marks but its sole X is ordinary, charge e. If its sole X is unmatched a, local eligibility forces −a (positive a cannot support either good up). By the thin-center obstruction just proved, w then touches a disk. Such distinct w are at most 2z, since a disk can only reach its two band boundary essentials.

Charges of a given mark type are distinct **among these partners**, since their vertices are distinct. The prior Q+e charge for the other saturated vertices may overlap them; explicitly allow the second copies of Q and e. We get
$$
A\le2S+2Q+2e+t_-+2z .
$$
Put Z=e+t_−+Q and W=(L+Z)/2+S. The predecessor's bound X≤2L+Z holds unchanged, and the just-proved estimate gives X=A+L≤L+2S+2Z+2z. Averaging the two yields
$$
X\le(3/2)(L+Z)+S+z\le3W+z .
$$

## Conclusion

The predecessor's estimate before substituting its saturated-mark bound was C/2≤2x+s_a+2(z+g)+2ℓ−(e+t_−+L+Q)/2. Including the retained S, this is C/2≤2x+s_a+2(z+g)+2ℓ−W. Since W≥(X−z)/3 and X=e+2s_a,
$$
C/2\le2x+s_a/3-e/3+(7/3)z+2g+2\ell .
$$
Weight this by 3/4 and the baseline C/2≤3x−s_a+3(z+g)+ℓ−2e by 1/4. The result is
$$
C/2\le 9x/4+5z/2+9g/4+7\ell/4-3e/4 .
$$
Using C=m−1+y and y=z+g+2ℓ gives 2(m−1)≤9x+8z+7g+3ℓ−3e≤9(x+y). Add Dm after the ceiling, since x+y=k−m+1. No computation is used.
