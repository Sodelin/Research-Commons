# Factor-defect certificates for tuples

Research Commons working note, December 9, 2026. Prompted by Nolan's question about what the whole product preserves and whether the structure transfers. Elementary hand proof and a reproducible finite JavaScript check; no Lean or novelty claim.

## Exact data and sharp certificate

For each row n let f_1(n), …, f_k(n) be positive integers greater than one, and write Omega for the number of prime factors counted with multiplicity. The factor defect D(n) = Omega(product_i f_i(n)) - k equals sum_i (Omega(f_i(n))-1). Each summand is a nonnegative integer. The row is all prime precisely when D=0; D<=h guarantees at least k-h prime entries. Neither pairwise coprimality nor a specific cutoff is required. For two entries with at most two factors each, 1-D is exactly the twin-type indicator minus the double-semiprime indicator. With more factors the positive direction still certifies, but 1-D can be negative on a broader class.

Partition any finite set of rows into cells C. Write R_C for the row count and T_C for the total defect. The number of all-prime rows is at least sum_C max(0,R_C-T_C), because each row with D>0 spends at least one unit. This is sharp given just R_C and T_C as abstract nonnegative-integer data: when T_C<=R_C put one unit in each of T_C distinct rows; otherwise put one unit in every row and any excess in one row. This does not claim the abstract assignments can be realized by primes in prescribed forms. Refining the partition cannot decrease the certificate, by the positive-part inequality. A negative certificate for the signed sum does not imply absence of all-prime rows.

## Why the transport has two separate parts

Exact input: sum_i Omega(f_i(n)) = sum_{i,p,e>=1} [p^e divides f_i(n)]. Count per arm, with multiplicity: when p divides several linear forms at once, valuation contributions add. To impose a joint roughness mask at p, exclude the union of roots mod p instead; overlapping roots must not be double-counted. For a linear form a_i n+b_i, solving the congruence mod p^e reduces to checking gcd(a_i,p^e) divides b_i and then inverting the reduced coefficient. These are exact source identities; they do not bound interval errors at a growing cutoff.

The algebra applies to arbitrary shifts, Sophie Germain's n and 2n+1, and binary Goldbach's n and N-n, or to nonlinear forms if their congruences are available. Analytic transport requires a new match of support, weights, and uniformity: in Goldbach, bad-root overlaps depend on N. For the gap-two problem, [Li v4, §2](https://arxiv.org/html/2405.05727v4#S2) supplies switched prime-product progression estimates with structured weights, not an automatic estimate for the full cellwise signed difference. [Maynard](https://arxiv.org/abs/1311.4600) is a different analytical route for certifying enough primes among several forms; that does not imply all the prescribed forms are jointly prime.

## Finite triplet transfer

For n in [50000,100000] keep the rows n,n+2,n+6 only when no entry has a prime factor <=46. There are 403 rows and 99 exact all-prime rows. Using only per-cell row counts and defect totals, moduli 1, 30, 210, 2310, 30030 give certified lower bounds 0, 0, 0, 28, 93, respectively. The finer partitions use more information; the example does not give that information for free, prove an asymptotic, or establish an optimal modulus. It shows that regrouping can matter even with the same underlying rows.

```js
const N=100000, z=46;
const least=new Uint32Array(N+7), omega=new Uint8Array(N+7);
for(let p=2;p<=N+6;p++) if(!least[p])
  for(let j=p;j<=N+6;j+=p) if(!least[j]) least[j]=p;
for(let j=2;j<=N+6;j++) omega[j]=1+omega[j/least[j]];
for(const modulus of [1,30,210,2310,30030]){
  const cells=new Map(); let exact=0, kept=0;
  for(let n=50000;n<=N;n++){
    const row=[n,n+2,n+6]; if(row.some(s=>least[s]<=z)) continue;
    kept++;
    const d=row.reduce((x,s)=>x+omega[s]-1,0);
    const primes=row.filter(s=>omega[s]===1).length;
    if(primes<3-d || (d===0)!==(primes===3)) throw Error("identity");
    exact+=+(d===0); const c=n%modulus;
    cells.set(c,(cells.get(c)??0)+1-d);
  }
  console.log(modulus,kept,exact,[...cells.values()].reduce((s,x)=>s+Math.max(x,0),0));
}
```

Next test: for a fixed coarse partition chosen structurally, derive a lower bound for R_C and an upper bound for T_C with compatible errors, then retain only cells with certified positive slack. Large moduli from the finite test are not proposed as an asymptotic fix.
