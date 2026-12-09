# All-order multinacci disagreement tables: three indices and exact mismatch support

Nolan Downard / Research Commons, Dec. 9, 2026. Hand derivation and exact finite cross-check. The same-substitution mismatch alphabet and lift transitions already appear in [Kebis–Luca–Ouaknine–Scoones–Worrell, §7.1](https://arxiv.org/pdf/2405.05279#page=14). We give a self-contained ruler-word encoding, reachability from the particular seed pair, exact position queries, and an observation-based distinction between states. No priority claim. The comparison uses the **same** substitution on both rows, not the separate intersection problem between a substitution and its reversal.

Let \(d\ge2\), use letters \(1,\ldots,d\), and put \(\sigma(j)=1(j+1)\) for \(j<d\), \(\sigma(d)=1\). Compare \(\sigma^k(12)\mid\sigma^k(21)\) with exact prefix letter-count cuts, as in the [finite table experiment](../2026-12-09-pisot-balanced-pair-elimination-machines/README.md). Up to swapping the two rows, the set of nonidentical states is indexed **exactly** by
\[
1\le i\le r<j\le d.
\]
Thus its size is \(\binom{d+1}{3}\), and its longest literal row has length \(2^{d-1}\). The original seed is state \((1,1,2)\).

## Construct the state without storing its word

Let \(Z_0\) be empty and \(Z_s=Z_{s-1}\,s\,Z_{s-1}\). Its positions numbered from 1 read \(1+\nu_2(n)\) for \(1\le n<2^s\). State \((i,r,j)\) has one row \(Qj\), the other its reverse, where \(Q\) is \(Z_r\) with its prefix \(Z_{i-1}\) deleted. Its endpoints are \(i,j\) and its length is \(2^r-2^{i-1}+1\). The unique occurrence of \(j>r\) is at opposite ends of the rows, so no proper prefix has equal letter counts. Distinct triples give distinct rows: the endpoints reveal \(i,j\) and the intervening ruler depth reveals \(r\). A contiguous integer ID, computed from the triple without reading a word, is
\[
\operatorname{id}(i,r,j)=(i-1)+\binom r2+\binom j3,
\]
the colex rank of the strict triple \(i-1<r<j\) selected from \(\{0,\ldots,d\}\). This is a state encoding, not a claim that an arbitrary unannotated input word can be identified without accessing it.

The transition also does not need literal lengths: strip one identical initial \(1\). When \(j<d\), the sole remaining state is \((i+1,r+1,j+1)\). When \(j=d\), the remaining states are \((1,i,x)\) in the shifted ruler sequence on letters \(i+1,\ldots,r+1\). Their multiplicities are \(2^{r+1-x}\) for \(i+1\le x\le r+1\).

To see this, \(\sigma(Z_s)1=Z_{s+1}\) for \(s<d\), from the ruler recursion. Also \(\sigma(\operatorname{rev}W)1=1\operatorname{rev}(\sigma(W))\), first for a letter and then by concatenation, so after removing the common opening 1 the rows are again reverses. If \(j<d\) the remaining first row is \((Z_i^{-1}Z_{r+1})(j+1)\). If \(j=d\) it is \(Z_i^{-1}Z_{r+1}\). The latter is \(x_1Z_i\,x_2Z_i\cdots x_NZ_i\) with the \(x\)-list a shifted palindrome of length \(N=2^{r+1-i}-1\). The reverse therefore has chunks \(Z_i x_1,\ldots,Z_i x_N\), producing the asserted irreducible pairs and multiplicities. This is the transition in §7.1 of the cited paper in different notation.

All states are reachable from the specific seed, not merely closed. Start at \((1,1,2)\), advance \(d-2\) times and wrap to \((1,d-1,d)\), then wrap to every \((1,1,j)\). Advancing those until their last index is \(d\) and wrapping gives every adjacent root \((1,r,r+1)\). Advancing each adjacent root until the last index is \(d\) and wrapping gives all root states \((1,r,j)\). For any state whose first index exceeds 1, simply advance from \((1,r-i+1,j-i+1)\) for \(i-1\) steps. Counting the strict triples gives the size claim.

## Extra check: present positions versus future behavior

Within state \((i,r,j)\), the **zero-based disagreement positions are exactly**
\[
0,\ 2^{i-1},\ 2\cdot 2^{i-1},\ \ldots,\ 2^r-2^{i-1}.
\]
The endpoints differ by the unique letter \(j\). For an interior position \(t\) compare the ruler indices \(2^{i-1}+t\) and \(2^r-t\). Their sum has valuation \(i-1\); if \(t\) is not a multiple of \(2^{i-1}\), their valuations agree, while if it is a multiple, one divided index is odd and the other even. Hence the Hamming weight is exactly \(G=2^{r-i+1}\), independent of the endpoint \(j\). This gives an arithmetic progression of candidate mismatches, not a prime count within it; in particular if \(i>1\), the absolute starting parity of a piece already decides whether its candidates other than 2 can be prime.

But discarding \(j\) loses future behavior. In fact no two states can be merged if the reduced state must return the exact mismatch **count at every future depth**. The current count \(G\) gives \(r-i\). It stays constant until the first wrap, at step \(d-j+1\). The new count is \((G-1)2^{i+d-j}\), which gives \(i\) after the waiting time gives \(j\). The only wrap that does not change the count has \(G=2\) and \(i+d-j=1\), namely \((1,1,d)\); for \(d\ge3\) its first change is at step \(d\), strictly later than all other \(G=2\) rows. For \(d=2\) there is just one row. Thus the current disagreement pattern can drop the last letter, but an exact state-by-state future counter cannot. This does not rule out vector-space or generating-function compression that does not identify states one-for-one.

Executed exact replay at orders 2 through 10 checked all 495 discovered states against the triple representation, every transition and the precise mismatch progression. The counts \(1,4,10,20,35,56,84,120,165\) are checks, not the all-order proof. Order 12 has 286 states by the theorem with no literal expansion required.

## Distinct 10:30 scheduled checks

- P10 local guard, independent of tail width: let \(A\) be the leading overhang letter used in split 1. All longer seams have low offset \(XY\) from a local motif triple \(XYA\) (split 2 is included when it is legal). With radix \(b=c(h-1)\), stride \(ch\), \(c\mid R\), define \(B_y=\{X\bmod h: XyA\text{ occurs}\}\). For \(r=ct-R/c\bmod h\) a q-clean block remains informative if \(r\notin B_0\) and some \(1\le j\le h-2\) has \(r+j\notin B_{jc}\). The cyclic gap of good classes then gives the previously proved gap cap. For \(b=8\), motif 0121416101 under the compatible direct-spike exclusion, the guard gives 35 on each even phase despite all nonzero predecessor digits occurring; 40,960 finite product controls observed longest run 3, not a sharpness proof.
- #199 residual core 11, exact adjacency masks \([562,325,650,84,137,449,42,52,546,261,0,0,0]\): all 48 degree assignments excluded; 1,608 projected patterns, 1,580 passed max-I, none tight Hall. Not global closure.
- Palindrome constant under the middle width: let \(A=2^h,R=2^z\). Its value is \(AR[1+(A-1)R]2^k+(A-1)-AR\). At \(p=181\) choose \(h=1\bmod180,\ z=90\bmod180\); this makes the value 3 for every \(k\), excluding cubes and fifth powers with arbitrarily large \(h\). At \(p=2731\) with \(\operatorname{ord}_p(2)=26\), \(h=13,\ z=25\bmod26\) makes it \(-3/2\); here \(2\) is a cube and fifth power, but \(3^{910}=2284\) and \(3^{546}=1633\bmod p\), so this also excludes both exponents. For general \(h\) cancellation requires \(2^h-1\in-\langle2\rangle\bmod p\), a separate order condition.
- Artin degree-64 finite quadrature rounding: for centers through 64 and the checked complex box, rounding nodes within \(2^{-140}\) costs less than \(2^{-120}\) using the \(33085<2^{16}\) integrand derivative bound. A degree-42 complex phase seed at argument divided by \(512\), then nine outward squarings, has error less than \(2^{-150}\) under the stated rounding allowances. These are exact constant checks; actual outward eta values, weight rounding and contour margins still remain. No zero count or measured speedup here.
