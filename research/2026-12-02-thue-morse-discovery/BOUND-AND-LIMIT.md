# Phase reconstruction with and without a finite bound

Let t(x) be the parity of the binary digit sum of a nonnegative integer. A bit query at an integer offset i≥0 returns t(x+i) for the unknown phase x.

**Finite exact optimum.** If 0≤x<B, with B≥1, the worst-case number of deterministic adaptive bit queries needed to identify x is exactly m=ceil(log2 B). For B=1 use no queries. The lower bound follows because a binary tree of depth d has at most 2^d leaves, so it cannot identify B phases if 2^d<B.

The lower and upper directions are kernel-checked in [OptimalTree.lean](OptimalTree.lean) as existence of a correct tree of depth at most k iff B≤2^k. Here is a short hand proof of the upper bound.

For the upper bound, first ask for p=t(x). For j=m−1,m−2,…,1, assume the higher bits have been determined and put u=floor(x/2^(j+1)). Write x=(2u+b)2^j+r where b is the next unknown bit and 0≤r<2^j. Put Q=u if u is even and Q=u+1 otherwise. Query y=t(x+(2(Q−u)+1)2^j). This offset is 2^j or 3·2^j. By the dyadic block identity, p=t(u) xor b xor t(r). Depending on b, the high block index in the shifted query is 2Q+1 or 2Q+2. Both have digit parity 1 xor t(Q): t(2Q+1)=1 xor t(Q) and t(2Q+2)=t(Q+1)=1 xor t(Q) since Q is even. Thus b=p xor y xor t(u) xor 1 xor t(Q). After the high bits are recovered, p determines the low bit. There are exactly m queries on every path for B≥2; no finite test is needed as an assumption.

The [bounded-domain executable control](adaptive_optimal_all_B.py) checks representative finite cases; [optimal_query_small.py](optimal_query_small.py) is a separate finite decision-tree check. Neither is the all-B proof.

**Unbounded negative (Lean).** Given any phase a, fix a deterministic state machine, a finite realized trace, and a gap. The prior prefix alias lemma gives a phase b>a+gap with matching observations at every query in that trace (embed the finite query set in one prefix), but a cofinal supply of mismatches. Exact agreement on the queried offsets inductively replays the same states and output on b, even though queries are adaptive. In particular a sound positive finite-trace procedure for eventual agreement with a cannot terminate with true even when the actual phase is a. This concerns only the declared bit oracle; it does not forbid reading an explicit phase index.

**Finite action reduction (hand).** Choose a power of two L≥B. Write a query offset as qL+r, r<L. For x<B, at most one carry crosses L, so its answer vector depends only on r and (t(q),t(q+1)). All four pairs occur for q∈{0,1,2,5}. Consequently the offsets [0,6L) represent every possible binary split, exactly, for this finite decision problem.
