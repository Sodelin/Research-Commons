# Prime tuple fibers and exact pattern counts

Research Commons, December 9, 2026. Nolan proposed testing whether the exact gap-two representation transfers to prime triplets and arbitrary tuples. Elementary hand derivations and finite independent checks; no Lean or novelty claim.

## Exact shared progression

For distinct integer offsets H=(h_1,...,h_k), fix positive divisor markers d_i and consider n+h_i=d_i q_i. The simultaneous congruences n=-h_i modulo d_i have a solution if and only if gcd(d_i,d_j) divides h_i-h_j for every pair. Necessity is subtraction. For sufficiency, at each prime choose a congruence with maximal prime-power modulus; pairwise compatibility makes all lower-power congruences match it. Combine the independent prime-power congruences by CRT. Thus the complete solution is n=n0+L t with L=lcm(d_1,...,d_k), and q_i=(n0+h_i)/d_i+(L/d_i)t. All interval and factor-order bounds can be intersected on the one integer parameter t. This exactly transports the [two-arm factor fiber](https://github.com/Sodelin/Research-Commons/blob/31a428a48990ab1f1b6cf1f079707ee06ede43a9/research/2026-12-09-product-fibers-three-views/README.md), but solving the congruences does not make the cofactors prime.

## Exact nonnegative count, before estimates

For a finite n-window with all arms >1, record one monomial per row: product_i x_i^(Omega(n+h_i)-1), where Omega counts multiplicity. The coefficient for an exponent vector counts its exact pattern. The constant coefficient is the exact all-prime count; substituting all x_i=z yields the histogram of total defect and preserves this constant coefficient. Keeping only the signed score 1-D, or its sum, generally loses this coefficient. This reformulation does not supply a new way to estimate the coefficients. All pair marginals can also lose the all-prime count: uniform even-parity and uniform odd-parity distributions on three binary coordinates have the same one- and two-coordinate marginals, but different probability for 111. This is an information counterexample, not a claim about realizable prime distributions.

## What is genuinely different across tuples

For a squarefree finite wheel W, the count of residues with no arm divisible by p|W is exactly product_{p|W}(p-nu_p), where nu_p is the number of distinct residues taken by the offsets mod p. For H=(0,2,4), nu_3=3 and there is no surviving residue mod 3; the sole all-prime triple of positive starts is (3,5,7). For H=(0,2,6) and (0,2,8), the entire nu_p profile is identical: 1 at p=2, 2 at p=3, and 3 at all larger primes, since all nonzero pairwise differences have prime factors only 2 and 3. Thus every complete squarefree wheel gives the same total in both cases. The allowed residues are already different mod 5: {1,2} versus {1,4}. Exact complete-period totals therefore forget phase even before actual primality or growth of W is considered.

Finite check: for n from 50,000 through 100,000 inclusive, a least-prime-factor sieve counted respectively 0, 99, 100, and 13 all-prime rows for (0,2,4), (0,2,6), (0,2,8), and (0,2,6,8).
```js
const N=100008, a=new Uint32Array(N+1);
for(let p=2;p<=N;p++) if(!a[p])
  for(let j=p;j<=N;j+=p) if(!a[j]) a[j]=p;
for(const H of [[0,2,4],[0,2,6],[0,2,8],[0,2,6,8]]){
  const maskCounts=Array(1<<H.length).fill(0);
  for(let n=50000;n<=100000;n++){
    let k=0;
    H.forEach((h,i)=>{if(a[n+h]===n+h) k|=1<<i;});
    maskCounts[k]++;
  }
  console.log(H,maskCounts,maskCounts.at(-1));
}
```
This is an exact finite distinction, not evidence for differing leading asymptotic constants or infinitude. The next meaningful estimate would have to retain phase or separate the zero-defect coefficient on growing intervals.