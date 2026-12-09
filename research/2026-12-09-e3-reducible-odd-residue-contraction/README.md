# Integer residue contraction in the reducible (4,−2) system

Dec. 9, 2026. For σ(A)=AAB, σ(B)=A^8 followed by fixed terminal words of lengths 2 and 8 respectively, every terminal label is distributed equally over the three integer residue classes, to error O(√X) in each prefix of length X. This concerns **integer positions**, not primes or alignment between two different words.

Fix a terminal label and define F_{A,k}(z),F_{B,k}(z) as its weighted counts by local zero-based position, with weight z^n. Write L_k for the expanded A-length, so L_0=2,L_1=12 and L_{k+2}=2L_{k+1}+8L_k. For a primitive cube root z, F updates with matrix
```
M(r) = [[1+z^r,z^(2r)],[sum_{j=0}^7 z^(jr),0]],  r=L_k mod 3.
```
Since the (A,B) lengths cycle (2,2)→(0,1)→(1,0)→(2,2) modulo 3, the time order is M(2),M(0),M(1). Put U=[[-1,1],[-1,0]]; M(2)=zU and M(1)=z²U, so the three-step product is U M(0) U=[[-5,6],[3,-2]], with distinct eigenvalues 1 and −8. Therefore both Fourier counts are O(2^k) on complete depth-k blocks. A prefix in the minimal containing block decomposes into boundedly many complete siblings per depth. Its Fourier count is consequently O(2^k)=O(√X), since containing block length grows as 4^k. Fourier inversion gives each count as one third of the total label count, plus O(√X). This argument applies to any actual labels in the prescribed two terminal words, including repetitions.

## Moving odd moduli

For an odd q and a nonzero character modulo q with effective denominator h>1, let ξ_k be the centered representative of its phase L_k times that character's frequency. The phase recurrence is ξ_{k+2}=2ξ_{k+1}+8ξ_k modulo one and no consecutive phases can both vanish: the determinant −8 is invertible modulo h and the initial pair (2,12) is not simultaneously zero. When |ξ|<1/30 throughout a block the recurrence holds literally since the discrepancy is an integer of magnitude <11/30. The linear forms ξ_{k+1}+2ξ_k and ξ_{k+1}−4ξ_k grow in magnitude by factors 4 and 2, respectively, and at least one starts nonzero with magnitude ≥1/h. Thus at least one phase in every O(log(2h)) successive levels has magnitude ≥1/30.

The Fourier recurrence at phase ξ has absolute majorant dominated by the nonnegative substitution matrix. Normalize by its growth 4 and positive eigenvector (1,2); the dominating matrix is row-stochastic. At a phase of magnitude ≥1/30 both row sums decrease by a fixed constant, using strict triangle inequality for 1+exp(2πiξ) and for the 8-term geometric sum. Compactness provides a constant uniform in q. Consequently a complete block's nonzero Fourier counts are O(4^k exp(−c k/log(2q))) with absolute c>0 (given the fixed terminal lengths). Prefix descent and Fourier averaging give the integer residue counts
```
count(X; residue, label) = total_count(X; label)/q
                         + O(X exp(−c' log X/log(2q))).
```
This gives error o(X/q) uniformly for odd q≤exp((log X)^(1/2−ε)) at fixed ε>0. The explicit mod-3 argument above is stronger at q=3. No prime-number theorem, thin support estimate, or joint two-row law is inferred.

See [the six-lane transfer note](../2026-12-09-multinacci-one-length-and-cross-family-push/README.md) for exact modular prefix-rank and its validation.
