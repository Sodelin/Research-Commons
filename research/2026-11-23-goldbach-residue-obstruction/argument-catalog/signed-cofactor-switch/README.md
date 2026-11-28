# A signed cofactor switch removes a top band

**Status:** pointwise hand estimate with classical theorems, plus finite arithmetic replay. Not Lean-checked, not an explicit finite cutoff, and not a proof of Goldbach. Earlier [modulus-range notes](../modulus-ranges/README.md) used absolute term weights. The cofactor sign was already recorded in [the cofactor-cell ledger](../2026-11-23-cofactor-cells-1718z/README.md). Here the signed sum over the entire eligible cofactor population in a high-modulus band can be removed.

Fix a saving exponent \(A>0\). There is \(B=B(A)\) such that the following holds for each fixed \(K>B\). Write \(L=\log N\), \(\alpha=\sqrt N/L^K\), and take any interval \(I\subseteq[\sqrt N L^B,N/\alpha]\) and any common prime-prefix cutoff \(1\le y\le N\). For each even target \(N\), the sum
$$
 E_I(N,y)=\sum_{\substack{q\in I\\(q,N)=1}} \mu(q)
 \sum_{\substack{1\le n< N-\alpha q\\ n\le y}}
 \Lambda(n)\mu(N-n)\log\frac{q}{N-n}
 \left(\mathbf1_{q\mid N-n}-\frac1{\phi(q)}\right)
$$
is \(O_{A,K}(N L^{-A})\) for sufficiently large \(N\), uniformly in \(I,y\). Both the actual and model sums separately satisfy the bound *on this band*. For example, this removes the whole interval \([N/(2\alpha),N/\alpha)\) without making its relative width shrink. It also removes the upper portion down to \(\sqrt N L^B\). It does not control the central moduli (in particular \(q\asymp\sqrt N\)), the lower moduli, or a sum of absolute per-modulus errors. The prefix \(y\) must be common to all moduli; the moving endpoint itself remains different for each modulus. No average over targets is taken.

Sources and scope: [Huang and Li, §3.2](https://arxiv.org/html/2005.03811v2) for the long-divisor expression; [Moya](https://zenodo.org/records/21939906) for the corrected strict moving bound; [Cantarini](https://arxiv.org/abs/2607.09110) for a related target-averaged diagonal, not used in this proof. The classical inputs here are the maximal form of [Bombieri–Vinogradov, stated in Sedunova, Theorem 1.1](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1098.pdf), and the zero-frequency case of [Davenport's Möbius bound](https://aif.centre-mersenne.org/item/10.5802/aif.2401.pdf), with the elementary coprimality and weight deductions below. Divisor switching is classical; no priority claim.

## A uniform Möbius summation lemma

For fixed \(C_0,H>0\), \(N^{1/3}\le X\le N\), and positive integers \(M,J\le N^{C_0}\), uniformly for \(0\le z\le X\),
$$
 \sum_{\substack{u\le z\\(u,M)=1}} \mu(u)\frac{Ju}{\phi(Ju)}
 \ll_{C_0,H} XL^{-H}.
$$
First omit the totient weight. The restricted Möbius function is the convolution of \(\mu\) with the indicator of integers whose prime factors all divide \(M\); check the identity at each prime power. If the convolution divisor \(d\le\sqrt X\), use the ordinary uniform bound \(\max_{v\le X/d}|\sum_{u\le v}\mu(u)|\ll_P (X/d)L^{-P}\) for arbitrarily large \(P\), since \(X/d\ge N^{1/6}\) (smaller prefixes use the trivial bound when needed). The reciprocal divisor weight is at most \(M/\phi(M)\ll_{C_0} L\), by \(M/\phi(M)=\sum_{a\mid M}\mu^2(a)/\phi(a)\) or the elementary bound \(M/\phi(M)\le\zeta(2)\sum_{a\mid M}1/a\). For \(d>\sqrt X\), Rankin with \(\kappa=1/\log\log N\) gives the reciprocal tail at most
$$
 X^{-\kappa/2}\prod_{p\mid M}(1-p^{-1+\kappa})^{-1}.
$$
For \(p\le L^2\), the logarithm of the product is \(O(1+\log L)\) even with the elementary integer harmonic bound \(\sum_{2\le m\le L^2}1/m\), since \(p^\kappa\le e^2\); for \(p>L^2\), use \(\omega(M)\ll_{C_0} L\) and \(p^{-1+\kappa}\le e^2/L^2\). Rankin's exponential saving beats any logarithm. This establishes the unweighted bound, also if \(X\ge N^c\) for any fixed \(c>0\).

For the weight expand
$$
 \frac{Ju}{\phi(Ju)}=\frac{J}{\phi(J)}
                 \sum_{\substack{a\mid u\\(a,J)=1}}\frac{\mu^2(a)}{\phi(a)} .
$$
The absolute contribution from \(a>L^D\) is \(O(L X L^{-D/2})\), using \(\phi(a)\ge\sqrt{a/2}\) from the prime-power Euler factors. For smaller \(a\) coprime to \(M\), use \(\mu(av)=\mu(a)\mu(v)\mathbf1_{(v,a)=1}\) (only squarefree \(a\) matter), and the unweighted lemma with \(aM\) in place of \(M\). First fix a large \(D\), then a large unweighted saving exponent. This proves the displayed bound.

## The model

Partition \(I\) dyadically into intervals \([U,V]\) of ratio at most two, with open/closed endpoints as given. There are \(O_K(1+\log L)\) pieces. For a fixed \(n\), the admissible \(q\)'s are the part of one piece strictly below \((N-n)/\alpha\). Apply the lemma with \(X=2U, M=N,J=1\) (or the true upper endpoint) and then partial summation with the function \(q^{-1}\log(q/(N-n))\). Its sup norm and variation on the interval are \(O(L/U)\), so the signed inner model sum is \(O_H(L^{-H+1})\), uniformly in \(n\). Multiply by \(\sum_{n\le N}\Lambda(n)\ll N\) and absorb the number of pieces and log factors by choosing \(H\).

## The actual term

Work on one modulus piece \(q\in[U,V]\), \(V\le2U\), retaining endpoint conventions. Put \(k=(N-n)/q\); then \(\alpha<k\le X_k=N/U\). The summand becomes exactly
$$
 -\Lambda(N-kq)\mu(k)\log k\;\mu^2(q)\mathbf1_{(q,k)=1}.
$$
Terms with \((n,N)>1\) have \(n\) a prime power with base dividing \(N\); their total, even before the cutoffs, is \(N^{o(1)}\), by the at most \(O(L^2)\) possible \(n\), the divisor bound on \(N-n\), and the logarithmic weights. Ignore them. For the others, \((kq,N)=1\) automatically whenever \(kq=N-n\).

Expand squarefreeness as a sum of \(\mu(d)\) over \(d^2\mid q\), and coprimality as a sum of \(\mu(e)\) over \(e\mid(q,k)\), truncating both at \(D=L^{d_0}\). In replacing their product use the identity \(ab-a'b'=(a-a')b+a'(b-b')\) with \(a=\mu^2(q)\), \(b=\mathbf1_{(q,k)=1}\). In the enclosing box \(q\le2U, k\le N/U\), the first tail has total absolute contribution
$$
 \ll NL^2\sum_{d>D} d^{-2}.
$$
For the second tail count \(q\) divisible by \(\lambda=\mathrm{lcm}(d^2,e)\) and \(k\) divisible by \(e\). Both counts use floors over ranges starting at one. Since \(\lambda\ge d\sqrt e\), this tail contributes
$$
 \ll NL^2\sum_{d\le D}\frac1d\sum_{e>D}e^{-3/2}
 \ll NL^2(1+\log D)D^{-1/2}.
$$
Thus fix \(d_0\) large in terms of \(A\). For the bounded \(d,e\) sum retain \((kde,N)=1\) and then drop the original \((n,N)=1\) gate, costing \(N^{o(1)}D^2\) by the same prime power enumeration. This step does not drop any nonexceptional \(q\)-coprimality condition, because on actual terms \((N-n,N)=1\) implies \((q,N)=1\).

For each \(d,e\), the progression for the remaining prime variable is \(n\equiv N\pmod{k\lambda}\), reduced by \((kde,N)=1\). Its interval is the intersection of the original \(1\le n\le y\) with \(N-kV\le n\le N-kU\), with the piece's endpoint conventions. Its continuous length is
$$
 \ell(k)=\max(0,\min(y,N-kU)-\max(0,N-kV)).
$$
The differences between strict, nonstrict and rounded endpoints cost \(O(L)\) per pair of prefixes and can be included in \(N^{1/2+o(1)}\) after summation; at the original upper cutoff \(k>\alpha\) remains exact. Both prefixes in the interval fall under the same maximal Bombieri–Vinogradov theorem. The map \(k\mapsto k\lambda\) is injective for each fixed \(d,e\). All its moduli are at most \(\sqrt N L^{-B}D^3\). Pick Bombieri–Vinogradov saving exponent \(>A+2d_0+5\) and then \(B\) above the corresponding threshold exponent plus \(3d_0\). Even after summing the absolute progression approximation errors over at most \(D^2\) choices and paying \(\log k\), the total over all pieces is \(O(N L^{-A})\).

The remaining signed principal sum for a fixed \(d,e\) (up to its coefficient \(\mu(d)\mu(e)\)) is
$$
 -\sum_{\substack{\alpha<k\le X_k,\ e\mid k\\(kde,N)=1}}
    \mu(k)\frac{\log k\,\ell(k)}{\phi(k\lambda)}.
$$
If \(e\) is not squarefree or \((de,N)>1\) the original joint term vanishes. Otherwise write \(k=et\), use \(\mu(k)=\mu(e)\mu(t)\mathbf1_{(t,e)=1}\), and apply the lemma with \(J=e\lambda, M=eN\) on dyadic blocks \(t\asymp T\). Such blocks can be taken with \(T\ge \alpha/(2e)\ge N^{1/3}\). After factoring \(Jt/\phi(Jt)\) into the lemma, the residual weight is \(\log(et)\ell(et)/(Jt)\). Its sup norm and total variation are \(O(NL/(JT))\): \(\ell\) has only a bounded number of affine pieces and lies between zero and \(N\). Partial summation gives \(O_H(N L^{1-H}/J)\) per block, uniform in \(y,U,V\). Summing even by the crude \(D^2\) bound and both dyadic counts is cheap after choosing \(H\). This completes the signed actual estimate.

## What remains

This cancels the portion whose switched cofactor moduli, including the square and gcd divisor factors, fit inside ordinary Bombieri–Vinogradov. It does not justify dropping the complementary band: when switched cofactors reach the square-root scale without logarithmic slack, the enlarged moduli no longer fit the cited theorem. There is no per-modulus absolute estimate here and no candidate-supply conclusion. No bound on an effective Goldbach threshold follows. The included replay verifies discrete sign, coprimality, endpoint and expansion identities, not either asymptotic analytic input.

The model proof in fact works by itself on any modulus interval contained in `[N^c, N/alpha]` for any fixed `c>0`. For each dyadic block the same restricted Möbius estimate applies with the lower power `N^c`; paying up to `O(log N)` dyadic blocks rather than `O(log log N)` costs one more logarithm. In particular on the central band this identifies the actual progression term, not its signed aggregate model, as the remaining obstacle. This does not discard the model at very small moduli.

Replay: `python3 replay.py | diff -u REPLAY.txt -`. The test keeps log(k) as a formal common factor for each keyed (k,q) coefficient, and tests the nonexceptional sign/expansion identities, not the asymptotic estimates. It passed 160 rational-cutoff fixtures, 3,037 eligible divisor pairs.
