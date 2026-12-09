# Why the reducible disagreement pieces do not close

Nolan Downard / Research Commons, December 9, 2026. Hand proof. Strengthens the bounded stop of the [balanced-pair experiment](../2026-12-09-pisot-balanced-pair-elimination-machines/README.md) for \(4,-2\). This is not a prime distribution result.

Fix integers \(B>C\ge2\), and let
\[
\sigma(a)=a^{B-C}b,\qquad \sigma(b)=a^{BC}.
\]
Its incidence roots are \(B,-C\). Compare \(\sigma^k(ab)\) and \(\sigma^k(ba)\) at the same indices and cut at every return of the difference of prefix letter-count vectors to zero (the balanced-pair rule). The maximum absolute difference between the two prefix counts of \(b\) is \(\Theta(C^k)\); in particular the irreducible pieces encountered over all depths have unbounded length. No finite table whose states are literal irreducible pairs can describe this inflation closure.

## Proof

Write \(A_k=\sigma^k(a)\), \(L_k=|A_k|\). Directly \(L_0=1,\ L_1=B-C+1\), and the incidence recurrence gives
\[
L_k=\frac{B+1}{B+C} B^k + \frac{C-1}{B+C}(-C)^k,\qquad
L_k-BL_{k-1}=-(C-1)(-C)^{k-1}.
\]
The two words are \(A_kA_{k-1}^{BC}\) and \(A_{k-1}^{BC}A_k\). Use the exact additive letter weight \(F(a)=1,\ F(b)=-B\); hence \(F(\sigma(W))=-CF(W)\). For a consecutive subword of length \(n\) in an inflated letter, decompose it into maximal complete substitution subblocks. At each depth \(j\) there are at most twice the maximum substitution length complete subblocks (only two boundary paths can remain partial). Each complete depth-\(j\) subblock has length \(\gg B^j\) by the positive Perron component and weight \(O(C^j)\). No complete inside subblock can therefore have \(j>\log_B n+O(1)\). Summing the geometric series gives subword weight \(O(n^\theta)\) with \(\theta=\log_B C<1\). The same estimate holds across a bounded number of depth-\(k\) letters or depth-\((k-1)\) letters.

Look at the two prefixes of the same integer length \(B L_{k-1}\). The prefix of the second word is exactly \(B\) copies of \(A_{k-1}\). The prefix of the first word differs from \(A_k\) only by a truncation or extension at its end of length \((C-1)C^{k-1}\). The changed subword is contained in \(A_k\) or in at most a bounded number of its successive depth-\((k-1)\) neighbors, and has weight \(O(C^{k\theta})\). Before that correction the weight difference is
\[
F(A_k)-BF(A_{k-1})=(-C)^k-B(-C)^{k-1}=-(B+C)(-C)^{k-1}.
\]
Because \(C^\theta<C\), the correction is \(o(C^k)\), proving a lower bound of order \(C^k\) on the weight difference of these equal-length prefixes. For equal-length words \(F=|\text{word}|-(B+1)\#b\), so the \(b\)-count gap has that order too. The same subword bound applied to arbitrary prefixes of either word (there are two depth-\(k\) seed letters on each side) gives the matching \(O(C^k)\) upper bound.

Every cut resets the abelianization difference to zero, and inside a piece its \(b\)-count difference is bounded by that piece's length. The large discrepancy just proved must therefore occur inside a piece of length \(\gg C^k\). This proves literal nonclosure, rather than merely failure to terminate by a prescribed finite threshold. It also gives an \(\Omega(C^k)\) lower bound on Hamming disagreements, since a disagreeing coordinate changes the prefix \(b\)-count difference by at most 1.

## What remains

The correct next representation would track an unbounded numeric imbalance (compressed by the exact \(-C\) scaling), not another catalogue of literal pair types. This lower bound does not show that the proportion of disagreements stays large, does not rule out a succinct symbolic comparison, and does not give a prime reference law for these systems. The independent residue and integer-endpoint information is in the [reducible time-change test](../2026-12-09-proofbridge-1015-time-change-and-exponent-test/README.md).
