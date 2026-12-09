# Order-sensitive semiprime weights with conserved total charge

December 9, 2026. Nolan asked whether the exact prime/semiprime distinction permits a graduated score that preserves the target. The following is an elementary identity, a controlled transfer to factor boxes, and a finite check. No asymptotic sign or Lean claim.

Consider a finite set of anchored rows with one arm prime and the other arm N>1 prime or semiprime; semiprime means product of two primes, counting repetitions. Denote the number of rows by C and number of twin-type rows by P. Let f:[0,1]→[0,1] satisfy f(1)=0 and f(t)+f(1−t)=1. In each row charge its other arm by the sum, over prime factors p of N with multiplicity, of f(log p/log N). If N is prime, its charge is zero. If N=pq, the arguments add to one, hence charge exactly one: this also holds for p=q because there are two incidences of weight 1/2. Consequently

    P = C − total charge on smaller-factor incidences − total charge on larger-factor incidences.

A square has two coincident incidences, not two distinct factors. The two individual terms are not fixed, but their sum is exactly invariant under any choice of complementary f. Choosing f(t)=1−t extends the arm charge to Ω(N)−1 for all N>1, since the prime-factor logarithms add to log N. This does not extend the invariance of arbitrary f to arms with three or more factors. If the task is to bound all semiprime rows by counting only one factor, a charge below one for an actual composite cannot serve as a pointwise lower-certificate for P unless the omitted charge is estimated separately.

## A smooth factor-ratio version, and what an estimate can import

An alternative complementary transfer (it can depend on N through the factors) is to give p weight q/(p+q) and q weight p/(p+q). The first is a logistic function of log(q/p), with derivative at most 1/4. If each factor lies in a box of log-width at most δ, either charge changes by at most δ/2 across that box. Thus a constant-weight box surrogate can be proved to differ by at most δ/2 times the number of eligible rows in that box (twice that if picking constants independently for both terms). For strictly matched constants the sum of charges remains exactly 1. This provides an interface between a smooth per-factor gradient and a theorem for constant-weight boxes, such as [Li v4 Lemma 2.4](https://arxiv.org/html/2405.05727v4#S2) for its specific switched terms and structured sieve weights. It does not extend a box estimate to unsupported regions, control the full jointly rough main term, or justify paying only one of the charges.

## Finite retained-order check

Use the prior fixed cell n≡11 mod30 in [500000,1000000], n prime, n+2 free of prime factors <=100. Direct factorization yields 1,199 prime companions and 754 semiprime companions. Their smaller-prime factor bands [101,249], [250,499], [500,1000] contain 318,242,194 respectively. For the smooth ratio weights the two charges sum to 754 exactly; evaluated numerically, the split is 634.0385435084 and 119.9614564916. Dropping the second charge would turn the purported count 1199 into about 1318.96. The signed correction matters even though every row was classified correctly.

This shows how to use ordered factor sizes without changing the exact quantity. The next analytic issue is whether the two charges can be estimated, jointly or in switched roles, with total error smaller than an independently positive margin on intervals escaping to infinity. A conserved weight alone supplies no such margin.
