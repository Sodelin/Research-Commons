# Uniform one-quarter excess lower bound for the adjacent five-offset ray

Let a,m≥2 be integers, D=a+1 and T=a+2. For a simple connected alternating cycle on offsets {0,1,a,D,T} with signed profile (am,−Dm,0,m,0), its row count N satisfies
$$
N\ge (a+2)m-1+\left\lceil\frac{m-1}{4}\right\rceil .
$$
The stronger trace is
$$
m-1\le4x+4z+3g+2\ell-e,
$$
where x=k−C, k=N−Dm, C is the paired-crossing count, z the disk count, g the smoothing-graph cycle rank, ℓ the negative-essential count, and e=c₀+c₁+c_D the anomalous ordinary cancellation count. This is hand combinatorics, not a full Lean proof, and it does not assert an exact fixed-a slope.

Dependencies: the paired-crossing and slot conventions, extended injection and two-ninths proof in proofbridge-2026-12-10-2100-five-offset-uniform-slope-three-fourteenths.md (SHA-256 34ec6e8db55a50a4d0c425751c0c313bc87feb68e8902e7d5720ec44f2d70569) and proofbridge-2026-12-10-2100-five-offset-uniform-slope-two-ninths.md (SHA-256 d95d4879002e5809433bc4893dd7a27acc18ced50ab53aebbbd64749dc4fc468). All notation and pre-substitution bounds remain those of the latter proof. This addendum saves two genuine overcharges in its last argument.

## Pre-substitution budget and chosen partners

Set s_a=c_a−C/2, s_T=c_T−C/2. An X mark is either an original anomalous ordinary edge or an unmatched a edge, with total X=e+2s_a; t_− counts unmatched negative T. At an essential v let X_v be its X-mark count, r_X(v) the assigned X reservation, and d(v) the number of good up links to essentials. A good up here is one whose full class between those two essentials is a singleton. A saturated vertex has X_v=1, r_X(v)=1, d(v)=1. Let A count saturated vertices, L=X−A, Q count unmatched positive T marks on X-bearing essentials, and
$$
S=\sum_{v:X_v\ge1,\ v\text{ essential}}
\left(X_v+\tfrac12\mathbf1_{v\text{ saturated}}-r_X(v)-d(v)/2\right).
$$
This slack is pointwise nonnegative by the old slot estimate; put W=(L+e+t_−+Q)/2+S. The prior proof establishes, before estimating W,
$$
C/2\le 2x+s_a+2(z+g)+2\ell-W.\tag{1}
$$

Every saturated vertex is positive, has its reserved X on its left singleton ++, and its good up with its right (higher) essential neighbor. Call a saturated vertex exceptional for this count if it has a positive T mark, or its sole X is anomalous ordinary. Charge each such vertex to one of its own Q or e marks, choosing just one when both are possible. For any other saturated vertex its unique eligible support for its right CC up is unmatched −a: no +T or ordinary mark is present, and +a is not eligible. Its higher partner cannot be weak: cross-support would make that −a and the weak partner's +T the originally matched a/T pair, contradicting both being unmatched. Thus the higher partner is strong. Distinct such saturated vertices have distinct higher partners, by essential nesting. Each partner has its left singleton occupied by the up, so has r_X=0 and is not itself saturated.

Classify each higher partner by the old proof:
* If X_v=0, charge one of its negative T marks, since it is positive and strong.
* If X_v≥2, or if X_v≥1 and d(v)=1, it has at least 1/2 of its own slack S, using r_X=0 and d(v)≤2.
* In the remaining case X_v=1 and d(v)=2. Charge one of its T marks if present (to t_− or Q); otherwise, if its sole X is ordinary, charge e. The only residual case is sole unmatched −a and two good essential ups. The thin-center lemma of the two-ninths proof forces this vertex to touch a disk. No new thin-center geometry is assumed.

## The two savings

First, no partner is saturated, so an e or Q mark charged at a partner is never on any of the exceptional saturated vertices charged initially. There is no need for a second copy of either type of mark. Negative T marks are used only at distinct partners. Slack charges use at least 1/2 at each of their distinct partners, costing at most 2S partners.

Second, no two charged partners can be consecutive in the full essential order. Each partner's immediate lower essential is its originating saturated vertex, and a partner cannot be saturated. A disk touches only the boundary essentials of its annular band; if there are two, they are consecutive in that full order. Thus no disk can touch two charged partners. Every residual thin partner touches at least one disk, so selecting any one of its disks gives an injection, costing at most z partners.

Together these statements give A≤Q+e+t_−+2S+z. Hence
$$
X=A+L\le2W+z,\qquad W\ge s_a+e/2-z/2 .
$$
Substitution into (1) gives C≤4x+5z+4g+4ℓ−e. Finally C=m−1+z+g+2ℓ, so
$$
m-1\le4x+4z+3g+2\ell-e\le4(x+z+g+2\ell).
$$
Use x+z+g+2ℓ=k−m+1, an integer, to take the ceiling and add Dm. No finite search is used.
