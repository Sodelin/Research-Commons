# Dispersed shifts in the fixed-target M=35 covariance

**Status:** Scoped pointwise hand bound using classical Selberg upper-bound sieve, plus finite exact tests of the local arithmetic. No new Lean claim, no prime asymptotic, and no Goldbach proof. Same analytic branch as [the close-quotient strip](../close-quotient-strip/README.md), but its restriction is cardinality, not an interval or closeness to the diagonal.

Fix even N, with gcd(35,N)=1 and 3∤N, Y=√N. Retain the actual comparable prime rows p≈Y with p∤N and A=35p, the two original signed allocation windows (both quotients ≍Y), reduced-residue gates, and common original cutoff. Write v_p(t) for their indicator difference and a_p(t)=(log t)Λ(N−At) on its actual prime quotient support, zero otherwise. As in the centered-row reduction, use c_p(t)=6 S·1_{t≡r_p mod 6}, where S=𝔖(35N). Under the coprimality assumptions the two-form singular product for t,N−At is S_p=𝔖(35pN)≈S uniformly. Put b_p(t)=a_p(t)−c_p(t) and let the signed indicators enforce the original windows before and after shifting.

## Result

For each row, let H_p be ANY set of at most T distinct nonzero shifts in the fixed O(Y) support, with 1≤T≤Y and h∈6Z. No interval, center, consistency between rows, or randomness is required. For any fixed integer k≥2,
```
Σ_p log p Σ_(h∈H_p) Σ_t |v_p(t) v_p(t+h) b_p(t) b_p(t+h)|
  ≪_k S² N Y^(1/k) T^(1−1/k) + O(N T log^6 N / Y).
```
In particular any such row-dependent, possibly dispersed selection with T≤Y/(log log N)^(2+η), fixed η>0, is o(N^(3/2)) by taking k sufficiently large; with bounded S every T=o(Y) qualifies. There is no averaging over N. This does not remove the remaining dense admissible shifts, and a union of many individually small subsets may still be critical.

## Proof

For a prime ℓ let Ω_ℓ be the roots of t(N−At) modulo ℓ, with size r_ℓ≤2. At fixed h the four-form roots are Ω_ℓ∪(Ω_ℓ−h), size ν_ℓ(h). Divide its local singular factor by the square of the two-form factor:
```
V_ℓ(h) = (1−ν_ℓ(h)/ℓ)/(1−r_ℓ/ℓ)^2.
```
Averaging over h modulo ℓ gives exactly 1: for each ordered pair of good residues t,t+h there is exactly one h. For ℓ≥5, outside Ω_ℓ−Ω_ℓ the union has size 2r_ℓ and V≤1 with V=1+O(ℓ^-2). There are at most four exceptional classes; in them V≤1+O(1/ℓ). Thus the kth moment is 1+O_k(ℓ^-2) (indeed cancellation of the first moment gives O_k(ℓ^-3)). At ℓ=2,3 with h∈6Z the V values are uniformly bounded. For ℓ>z=(log N)/100, a factor exceeding 1 must divide D_h=A·h·(N−Ah)·(N+Ah), a nonzero integer of size N^O(1): when ℓ∤A, the roots are 0 and N/A; when ℓ|A use this as an overinclusive exceptional set. Nonzero h and gcd(A,N)=1, A>1, rule out zero factors. Therefore the tail product is O_k(1) after taking the kth power, using at most O(log N/log z) divisors >z and reciprocal ≤1/z. The finite product on primes 5≤ℓ≤z is periodic in h/6 with period W=∏ℓ. Chebyshev (e.g. θ(x)≤3x for large x) gives W≤N^0.03≪Y. Exact CRT multiplication of kth moments and overcovering a final incomplete period by a full period prove, uniformly in p and N,
```
Σ_(0<|h|≲Y, h∈6Z) [𝔖_{p,4}(h)/S_p²]^k ≪_k Y .
```
The tail bound is used only for nonzero h; inclusion of h=0 in a finite-product periodic envelope is harmless. This is an upper moment of local factors, not a prime tuple asymptotic.

For fixed p,h, apply the classical Selberg upper-bound sieve (see [Green–Tao's primary paper](https://arxiv.org/abs/math/0405581) and the two-form level argument in [the catalog](../central-prime-pair-strip/README.md)). Use parameter R=Y^(1/20), four forbidden-root families, CRT main term with error O(ν(d)), ν(d)≤4^ω(d); the accumulated standard sieve remainder is R^(2+o(1)). The sieve denominator is bounded below by a constant times ∏_(ℓ≤R^c)(1−ν_ℓ/ℓ)^−1 for small fixed c, using the standard Markov truncation: expected log d under this small-prime product is Σ(ν_ℓ/ℓ)log ℓ≪c log R. Consequently the main upper bound is O(Y 𝔖_{p,4}(h)/log^4 N). Replacing the partial singular product by the full incurs only absolute bounded factors by the same tail argument (and four local roots at unexceptional primes); for h∈6Z this product is admissible and bounded below uniformly by a positive absolute constant. Since both quotients ≍Y, they exceed R. A reflected prime ≤R gives O(1) t because its form has spacing A≈Y; proper reflected prime powers cost O(log² N) t for each reflected form, since for each j≥2, x^j≡N mod p has at most j roots, each with O(1) lifts at x≤√N. The translated form has the same modulo-p constraint. Restoring log weights gives
```
Σ_t |v_p(t)v_p(t+h)| a_p(t)a_p(t+h)
   ≪ Y 𝔖_{p,4}(h) + log^6 N.
```
Cross and pure-center terms cost O(Y S²) for each shift by the two-form row mass bound and |c|≤6S. Hölder on arbitrary H_p yields Σ 𝔖_{p,4}(h)≪_k S² Y^(1/k)T^(1−1/k). Finally Σ_p log p ≪ Y. The proper-power error is YT log^6 N = NT log^6 N/Y as stated. Any additional allowed pointwise mask of sup norm at most one preserves the bound.

## Interface and provenance

This reduces the fixed-target covariance still needed by the [signed cofactor allocation branch](../signed-cofactor-switch/README.md), but supplies neither its dense signed saving nor the pointwise candidate supply in [proof assembly](../proof-assembly/README.md). The corrected Huang–Li moving-cut framework is due to [Huang–Li](https://arxiv.org/abs/2005.03811) and [Moya–Cantarini](https://zenodo.org/records/21939906); no change to that hypothesis is asserted. The next question is whether the actual residual error has support or weights allowing an Lᵏ transfer beyond thin sets, or whether the dense correlations require a different signed estimate. Classical local-factor arithmetic and sieve; no priority claim.

### Exact controls

The local identity and collision bound were checked for 320 small residue configurations and 6,716 shifts, and product factorization checked in eight CRT periods. These do not test prime asymptotics.

```js
function controls(){let rows=0,shifts=0,periods=0;
for(const p of [2,3,5,7,11,13,17,19,23,29,31])for(let z=0;z<p;z++)for(const size of [1,2]){
const O=new Set(size===1?[z]:[z,(z+1)%p]);const m=p-size;let sum=0, collisions=0;
for(let h=0;h<p;h++){const U=new Set([...O,...[...O].map(a=>(a+p-h)%p)]),good=p-U.size;if(good<0)throw 'occupancy';sum+=good;collisions+=+(U.size<2*size);shifts++}
if(sum!==m*m||collisions>size*size)throw [p,z,size,sum,collisions];rows++}
for(const a of [1,2])for(const b of [1,2])for(const c of [1,2]){
const ps=[5,7,11],ss=[a,b,c],W=385,g=p=>p===5?a:p===7?b:c;let sum=0;
for(let h=0;h<W;h++){const f=ps.map(p=>p-new Set([...Array(g(p)).keys(),...[...Array(g(p)).keys()].map(t=>(t+p-h%p)%p)]).size);sum+=f.reduce((a,b)=>a*b,1)}
if(sum!==ps.reduce((v,p,i)=>v*(p-ss[i])**2,1))throw [a,b,c,sum];periods++}
return {rows,shifts,periods}}
console.log(controls());
```
