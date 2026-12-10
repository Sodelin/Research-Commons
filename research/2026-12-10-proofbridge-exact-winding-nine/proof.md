# Exact winding nine for adjacent gaps a≥12

For integer a≥12, put D=a+1 and T=a+2. On offsets {0,1,a,D,T}, the simple connected alternating-cycle minimum for signed profile (9a,−9D,0,9,0) is
$$
N(a,9)=9D+11.
$$
This is explicit hand upper and hand reduction plus exact finite integer lower; it is not a full Lean proof. No new small-gap claim is made. The upper follows from n=1 of proofbridge-2026-12-10-2200-five-offset-long-neutral-returns-README.md (SHA-256 ec21151c1adc70ee4dbe151c4c85c5bf7cae426f150c6b478297d64265d35992), which supplies the exact winding-nine simple cycle at every stated gap.

## Hand classification of an equality contender

Use proofbridge-2026-12-10-2200-five-offset-uniform-slope-one-quarter.md (SHA-256 ce057817dd24faf4329352eb163854b362e351a613384640fc39f2a8283ed085). Its bound is k=N−9D≥10. At k=10 we have x+z+g+2ℓ=k−m+1=2 and m−1=8. Its separated inequality
$$
8\le4x+4z+3g+2\ell-e\le4(x+z+g+2\ell)=8
$$
forces g=ℓ=e=0 and equality in every intervening resource estimate. In particular, in the quarter proof's notation,
$$
A=Q+e+t_-+2S+z.
$$
The only possibilities are (C,x,z)=(10,0,2),(9,1,1),(8,2,0).

* **C10:** x=0 leaves no unmatched marks and no anomalous ordinary incidence, so there are no saturated vertices or charged partners. Equality in the displayed A bound is impossible because z=2.
* **C9:** equality requires the one disk charge actually be used by a thin higher partner. The partner and its originating saturated vertex each have one distinct X mark. But c_a,c_T≥5 by the crossing count and c_a+c_T=10 because e=0. Thus c_a=c_T=5 and X=2c_a−C=1, a contradiction.
* **C8:** all nine constituents are positive essentials and their nesting graph is the consecutive path. We may set t_−=0, as follows. Every existence of a higher charged partner is triggered by an initiating saturated vertex with no +T and sole unmatched −a. On their shared good up, the lower CC-up arm must use outgoing −a at original row r+2. The partner's RR arm cannot use outgoing +T at row r+1, since the two original edges would then be the matched crossing, not unmatched. This also rules out **all** proposed X_v=0 higher partners, even if carrying negative T: absent X, only +T could support their good up. In the charge categories of the quarter proof, a negative T token could therefore be used only on a partner with X_v=1 and d(v)=2. Such a vertex has both singleton slots occupied by the good ups, so r_−(v)=0. But in the pre-substitution joint budget (equation (1) of the quarter note, from the two-ninths proof), at any X-bearing v one pays r_−(v)≤t_−v. With no disks, parallels or negatives, strictness at any vertex would carry through to strictness of the final 8≤8 bound. Hence a negative T on such a partner is impossible at equality. If a negative T mark is not charged to any partner, the displayed A bound is itself strict. Thus t_−=0.

## Exact C8 path projection

The cancellation histograms in order (c_a,c_T,c₀,c₁,c_D) are 46000, 55000 and 64000: c_a,c_T≥4 and sum 10, e=0. For each, choose α∈[0,2c_a−8] for the positive unmatched a marks. All unmatched T are positive by the hand equality argument, so τ=2c_T−8. For each feasible u the ++,−−,down counts are
$$
p=c_T-\tau-u,\quad n=8-c_a+\alpha-u,\quad d=u+c_a-c_T+\tau-\alpha.
$$
Enumerate words with these inventories and weak compositions of all original marks on the nine vertices. The projection is the same local integer constituent search and indexed neighbor check proved in proofbridge-2026-12-10-2030-five-offset-kappa7-README.md (SHA-256 2381f2f170828645b68ad9955e9d6ab7e9d227880273db0b6ddf7b92bf90f975) and proofbridge-2026-12-10-2115-five-offset-winding-eight-k9-obstruction-README.md (SHA-256 c188df8a5c3583e791c3174fb97c653e03224eaaeed4ac04a93abfcca3c4ac2f); in particular a completed empty projected list excludes the record, and no positive projection is interpreted as a realization. The geometric conditions depend only on each constituent and its adjacent path neighbors, not on the number of essentials.

The exact runner proofbridge-2026-12-10-2200-five-offset-winding-nine-C8-equality.js has SHA-256 **6fb63b950f1dff780f7807fe57403db0937bb6871a680a2a1755e7f401bec723**. Run with `node --expose-gc --max-old-space-size=380` at default GAP=33 and direct `GAP=12`. Per-gap raw histogram counts are 970,200 / 21,432,600 / 8,785,350; survivors after the necessary word/mark screen are 735 / 3,774 / 519. All 5,028 are exactly rejected at both gaps and no constituent list reaches its visit or storage cap. The runner asserts those counts rather than inferring a universal negative from a sampled scan.

For all a≥13 transfer to the reference a=33. The admissible insertion threshold is a>2k−m+1=12; the contraction threshold is a>4k−m+2=33. The exact histogram, paired crossings and their signs are preserved as proved in proofbridge-2026-12-10-2000-five-offset-gap24-ordinary-up-transfer-README.md (SHA-256 1823d24557621331524cf9617eb589e7f484ad1f915a134190260cd14d110c7d). These thresholds are functions of the trial (m,k), not specific to that note's winding six. All other cases go to direct gap12 without a seam hypothesis. This closes the remaining C8 case and proves the formula.

All hashes use canonical UTF-8 with one terminal LF.
