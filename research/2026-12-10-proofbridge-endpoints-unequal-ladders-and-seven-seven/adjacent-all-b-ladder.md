# All-k constructive ladder for adjacent unequal lattice gaps

Normalize a finite integer offset menu to contain 0,1,b+1 with b≥2. Write R=max |t−1| and assume R≥b+2. For the profile (bm,−(b+1)m,m) on these offsets, put c=b−1 and
```
ψ(u)=bu−c ceil(u/2),     F=max{u≥0:ψ(u)≤R−1}.
```
Here F≥2, and the preceding sharp one-extra theorem says exactly that m≤F permits one canceled pair for m≥2. We prove that the minimum row count always satisfies
```
N ≤ (b+1)m + ceil((m−1)/(F−1)).
```
This gives the exact k=2 band F<m≤2F−1 for either available extreme and for every b≥2. It does not exclude two extras above that band, nor prove optimality of the upper bound at k≥3. The b=2 small-radius exclusions are separate finite results.

An ordinary up/down step uses offsets (b+1,1) or (0,1) with displacement +b or −1. A path with u up moves is specified by its u+1 down-run lengths d_0,…,d_u. If adjacent lengths sum to at most c, its consecutive occupied intervals are disjoint in ascending spatial order, because their top-to-next-bottom increment is b−d_i−d_{i+1}≥1. Its net rise is P=bu−Σd_i and its hull is [start−d_0,end+d_u].

At m=1 use the primitive; at k=ceil((m−1)/(F−1))=1 use the preceding one-extra witness. For k≥2 we have (k−1)(F−1)+2≤m≤k(F−1)+1. Consecutive blocks below each start with an exceptional row step from plus a to next minus b' (written (a,b')), and then an ordinary path.

## Upper extreme t=R+1

Use k−1 up paths O_i, with u_i=F−1 for i≥2 and u_1=m−F−(k−2)(F−1)∈[1,F−1]. Take d_j=c at odd j and 0 at even j. Each then begins with d_0=0, has net P_i=ψ(u_i)≥1 and terminal extension ε_i equal to c for odd u_i or zero otherwise. We have P_i+ε_i≤ψ(F)−1≤R−2, since bu−c floor(u/2)=ψ(u+1)−1. The final up path O_k has F ups and d_j=c on even j<F, zero otherwise. It has net Q=ψ(F)≤R−1 and no terminal extension, with initial extension c. Also Q≥b+1.

Starting at 0, take k (t,1) blocks: first O_1,…,O_{k−1}, then D^P_{k−1}, where D^h means h downward unit steps. Follow by k (0,t) blocks: first D^(P_j−1) in descending j=k−2,…,1, then D^(Q−2), then O_k.

Let C_i=Σ_{h≤i}(R+P_h), C_0=0. The O_i hulls for i<k are [C_{i−1}+R,C_i+ε_i]. The highest down hull is [C_{k−2}+2R,C_{k−1}+R]. The other positive-index down hulls are [C_{j−1}+2R,C_j+R−1], in descending j=k−2,…,1. The lowest down hull is [R−Q+1,R−1], and the final O_k hull is [−Q−c,0]. These are mutually disjoint: after the final O_k comes the lowest down hull, followed by alternating O_i and down hull i; the latter lies above O_i by P_i+ε_i≤R−2, and the middle down hulls end before O_{i+1}. The last ordinary step returns to 0.

After subtracting 1 from column layers, ordinary negative columns equal their rows. The exceptional minus destinations C_j+R−1 (j=k−2,…,0) move by +R to C_j+2R−1, precisely the gap one below the lower end of down hull j+1 and above the preceding O_{j+1}. The final exceptional minus destination −Q moves to R−Q, strictly between O_k and the lowest down hull. Thus all columns are distinct, and the transition identity gives the same columns on both signs. Ordinary ups total m; pure downs total ΣP_i+Q−k, so adding the other down runs gives bm−k normal downs. The k plus offset 0 exceptional steps supply the rest. Each sign uses t k times.

## Lower extreme t=1−R

Use k−1 up paths O_i with u_i=F−2 for i≥2 and u_1=m−k−(k−2)(F−2)−(F−1)∈[0,F−2]. The same odd-index down-run pattern gives P_i=ψ(u_i)≤ψ(F)−b−1≤R−b−2, initial extension zero, and terminal ε_i≤c. The last O_k has F−1 ups and down-run size c at all even indices including the final index if even. It has net Q=ψ(F)−b∈[1,R−b−1], initial extension c and terminal η≤c.

Starting at 0 take k (b+1,t) blocks (exceptional displacement R+b): first O_1,…,O_{k−1}, then D^(P_{k−1}+b+1). Follow by k (t,1) blocks (displacement −R): first D^(P_j+b) for j=k−2,…,1 in descending order, then D^(Q+b−1), then O_k.

Set C_i=Σ_{h≤i}(R+b+P_h), C_0=0. The intermediate O_i hulls are [C_{i−1}+R+b,C_i+ε_i]. The highest down hull is [C_{k−2}+2R+b−1,C_{k−1}+R+b]. The other positive-index down hulls are [C_{j−1}+2R+b−1,C_j+R+b−1] for j=k−2,…,1. The lowest down hull is [R−Q,R+b−1], and the final O_k hull is [−Q−c,η]. They are disjoint in the same alternating order: R−Q≥b+1>η, P_i≤R−b−2 and ε_i≤b−1 put every positive-index down hull above the preceding O_i, and the middle down hulls end one below the next O start. The cycle ends at 0.

The exceptional minus destinations C_{i−1}+R+b, i=1,…,k, move by −R to C_{i−1}+b. For i=1 this is b, above O_k and below the lowest down hull. For i≥2 it is above O_{i−1} and at most C_{i−2}+2R+b−2, strictly below down hull i−1. All columns are distinct. The m−k ordinary ups and k plus-(b+1) exceptional arcs give the m upper labels. The pure down total ΣP_i+Q+kb, plus the other down runs, gives bm lower labels. Each sign uses t k times. This proves the bound under either choice of extreme.

The finite executable replay checks the explicit geometry of both constructions for many b,R,m,k; the general upper bound itself is the row-interval proof above.
