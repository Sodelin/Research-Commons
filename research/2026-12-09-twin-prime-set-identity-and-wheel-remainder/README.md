# Twin centers as a set, and the exact remainder of a complete-wheel identity

Dec. 9, 2026. Companion to the [signed-midpoint stress test](https://github.com/Sodelin/Research-Commons/blob/2d958ab60422a36a7fb26208effee1ccdb033c6f/research/2026-12-09-twin-prime-sieve-sign-stress-test/README.md). This records a universal description and a precise missing estimate, not a proof of twin primes.

## The full set before any cutoff

Let C=⋃_(d≥2) (d²+d·Z_{≥0}). By the elementary smaller-divisor criterion, C is exactly the composite integers; using every integer d, not only primes, avoids presuming a prime list in the definition. The twin centers are precisely m≥3 with neither m−1 nor m+1 in C. More generally, for a finite shift set H, prime translates are the complement (within m+h≥2) of the union of C−h for h∈H. Each finite initial collection of the divisibility rays leaves arbitrarily large centers for H={−1,1}, by taking centers divisible by all the included divisors. Infinitude for the whole complement does not follow: this is the moving-cutoff issue, not absence of the underlying information.

## What the CRT rules actually force

Fix a physical interval I and an upper bound Y on its two neighbors, y=floor(Y^(1/3)), W the product of primes up to y, and P the primes y<p≤sqrt(Y). For the jointly W-rough center set S in I, let R=|S|, and D be the total divisibility incidences p|m−1 or p|m+1 for p∈P, without the square threshold. Define
```
mu = 2 Σ_(p∈P) 1/p,
E_I = Σ_(p∈P) (#{m∈S:m≡1 or −1 (mod p)} − 2R/p).
R−D = (1−mu)R − E_I.
```
For fixed W and P with y≥2, if I is an integer number of complete periods of W·∏P, then every admissible W residue splits uniformly across each p, and E_I=0 exactly, no heuristic. This is a finite wheel identity, not a statement that those periods fit naturally in intervals of length Y. By prime Mertens, at the cube-root cutoff mu→2 log(3/2)≈0.811. On physical intervals a sufficient quantitative goal is E_I/R<1−mu with R>0 at arbitrarily large heights. Since R−D is a lower bound for PP−SS in the checked setup, such a goal would suffice. The identity itself does not give the bound on E_I.

Concrete exact failure of pointwise transfer: take Y=121, y=4 and I={120}. The midpoint 120 survives W, but 119=7·17 and 121=11² both contribute, so R=1,D=2 and the score is −1. The corresponding complete wheel has mu=2(1/5+1/7+1/11)<1 and a positive average score. This refutes the assertion that complete-period sign holds on every interval, not any assertion about long physical intervals.

## Checks at physical cutoffs

Independent segmented marking from the [published smaller-factor replay](https://github.com/Sodelin/Research-Commons/blob/00446258badde649e2fa15794d794dcb50c5488c/research/2026-12-09-twin-prime-smaller-factor-six-lanes/check.js) was adapted to remove the square thresholds only in D; the actual group counts and the survivor counts stayed fixed. Reciprocal sums were enclosed by exact integer floor/ceiling at scale 10^12. The normalized remainder E_I/R below is displayed rounded, not an estimate inferred for larger intervals. I=[ceil(X/2),X], Y=X+1.

| X | R | D | R−D | mu (rounded) | E_I/R (rounded) |
|--:|--:|--:|--:|--:|--:|
| 10000 | 197 | 157 | 40 | 0.694679 | 0.102275 |
| 100000 | 1340 | 1086 | 254 | 0.764306 | 0.046141 |
| 1000000 | 9706 | 8109 | 1597 | 0.790526 | 0.044937 |
| 2000000 | 17634 | 14453 | 3181 | 0.789743 | 0.029867 |
| 10000000 | 71604 | 59259 | 12345 | 0.790993 | 0.036600 |

**Next question.** Does an exact grouping from the integers control the *sum of deviations* E_I, rather than assume the paired rough residues behave as if measured over their huge complete period? Repeated finite checks can falsify a proposed identity; they do not prove the universal sign.
