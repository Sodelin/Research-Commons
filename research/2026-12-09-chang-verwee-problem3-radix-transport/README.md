# Chang–Verwee Problem 3: what survives beyond binary Jacobsthal

December 9, 2026. This is a finished exact transport and integer-distribution theorem with a reproducible finite check. It is **not** an extension of the prime theorem to these other bases. Arguments and code were produced with substantive AI assistance and checked in ChatGPT under the Research Commons steward's direction. No Lean, priority or external referee claim.

[Chang–Verwee, §9.3 Problem 3](https://arxiv.org/html/2610.10026v2#S9.SS3) asks for the prime terminal-block frequencies of g=(2,1), with roots 2 and −1, and asks whether explicit dyadic classes suffice. The source's named prime question stays separate from the following extension.

## Theorem: fixed-ending frequencies in every fixed integer progression

For integer B≥2 take the companion recurrence
```
H_i = (B^i − (−1)^i)/(B+1), i≥1;
H_1=1, H_2=B−1, H_(i+2)=(B−1)H_(i+1)+B H_i .
```
The canonical code, read high first, consists of singletons 0,…,B−2 and pairs (B−1,a) for 0≤a<B. Concatenations of complete blocks, padded on the high end with singleton zeroes, give each represented integer its unique expansion up to those zeroes. Fix any legal complete low ending W of total digit length m, any fixed modulus q≥1, and any residue r modulo q. Then
```
#{n ≤ X: n ≡ r (mod q), complete low ending W}
    = X/(q B^m) + O_(B,q,W)(X^(1−δ))
```
for some δ>0. In particular every class of every fixed modulus contains infinitely many integers of every legal complete terminal block type. No rule that reads only a fixed residue of the integer can tell the terminal block exactly, even allowing finitely many exceptions. This theorem is about integers, not prime counts.

### Proof

**1. Why the code is exact.** Induct on padded length N. A high singleton a contributes aH_N and the tail fills [0,H_N). These form the first B−1 adjacent intervals. A high pair (B−1,a) contributes (B−1)H_N+aH_(N−1), for 0≤a<B, and the shorter tail fills [0,H_(N−1)). These B intervals complete [0,H_(N+1)) by the recurrence, without repetitions. The N=0,1 bases are direct.

**2. Exact signed-digit coordinate and inverse.** Let S_B(u)=Σ_i (−1)^i digit_i(u), with the least significant digit at index 0, and let C be the weight-value of W. A high tail coded as an ordinary base-B integer u is legal exactly when v_B(u+1) is even, where v_B counts the largest full power B^v dividing an integer, also for composite B. Indeed the only unconsumed maximum digit would occur in an odd final run of B−1 digits; internal odd runs consume the next nonmaximum digit. The exact represented value after appending W is
```
n = C + [B^(m+1) u + (−1)^m S_B(u)]/(B+1).
```
Put t=(−1)^(m+1) S_B(u), L=B^(m+1), x=(B+1)n+t−(B+1)C. Then x=Lu and S_B(x)=t. For v even and 1≤j≤B−1, the sector with u≡j B^v−1 mod B^(v+1) is exactly
```
x ≡ L(j B^v−1) (mod B^(m+v+2)),  S_B(x)=t
```
when x≥0. The first condition also gives the needed divisibility by L. This is an integer identity, not a prime estimate.

**3. Equidistribution of the value along admissible tails.** For a fixed nontrivial additive character modulo q, write its reduced denominator as d>1. A prime s dividing d either divides B, in which case H_i is a unit mod s (use the closed form), or does not divide B, in which case two consecutive zeroes modulo s would propagate backwards by the recurrence to H_1=0. Thus each consecutive pair of weight positions contains a position on which the character is nontrivial. Averaging that position over its B independent digit values gives modulus bounded by a fixed ρ<1, uniform over all nontrivial residues modulo q. This proves exponential cancellation in the number of freely varying consecutive digit positions in a complete base-B box.

For a cutoff u<Y, split the interval into the usual base-B boxes with a fixed high prefix and J free low digits, at most B−1 per J. Put V=floor(log_B(Y)/4). Discard the v_B(u+1)≥V tail, containing at most Y/B^V+1 integers. Also discard small boxes J<2V+2; their total size is O(B^(2V+2)). For each other box, refine by the bottom v+1 digits for v<V and j∈{1,…,B−1}. The remaining J−v−1 free digits are consecutive, at least V. All restrictions on legality now fix digits rather than constrain the middle. Fourier inversion bounds the discrepancy by O(Y ρ^floor(V/2)) plus the two discarded terms, hence a power saving for fixed B,q. Counting admissible tails before imposing the value progression gives (B/(B+1))Y+O(log Y): for each even v the density is (B−1)B^−(v+1). Finally the n-cutoff differs from u<(B+1)X/B^(m+1) by only O_W(log X) tail parameters by the exact formula. The factors cancel to give the claimed X/(q B^m).

## The next analytic gate for primes

Grouping digit pairs into radix B² gives independent weights a−b under the integer-box model, with mean zero, variance (B²−1)/6 and resonance lattice controlled by S_B(x)≡x mod B+1. The affine coefficient B+1 remains coprime to B, so the middle-digit denominator mechanism has a chance to transfer. The exact progression normalization already generalizes: for sector modulus M=B^(m+v+2) and reduced class r mod q, allowable t residues mod M correspond bijectively to the reduced lifts of r to lcm(q,M). There are φ(lcm(q,M))/φ(q) such lifts because the unit reduction map is surjective. Each would carry reciprocal relative weight in a prime count over that lift; averaging their weights over the M residues gives exactly 1/M, including composite B. This is only the arithmetic normalization. The missing link is an actual uniform signed-digit local limit on affine prime inputs, with the reduced denominator and error range justified from the primary theorems. The integer Fourier proof above does not supply that prime estimate. Nor does the binary residue obstruction prove that *every* argument using growing or approximate congruences must fail.

The direct analysis path is the general Fourier/carry machinery in [Mauduit–Rivat](https://ems.press/content/serial-article-files/32075#page=4) and prime rational-denominator cancellation in [Drmota–Mauduit–Rivat](https://www.dmg.tuwien.ac.at/drmota/DMRcomp.pdf#page=12), with an exact hypothesis match still required for the wider prime family. Next test B=3, the first radix with signed digit weights beyond −1,0,1. No finite count below can replace this step.

## Reproduction

Run this function body as JavaScript. It checks canonical bijection and signed-sector transport up to five radix digits in B=2,…,6, and exact reduced-lift counts across fixed moduli.

```js
const BITS=[2,3,4,5,6], qs=[2,3,4,5,6,8,9,10,12,15];const gcd=(a,b)=>b?gcd(b,a%b):a, mod=(x,q)=>(x%q+q)%q;
const phi=q=>{let n=0;for(let i=0;i<q;i++)n+=gcd(i,q)===1;return n;};
const S=(x,b)=>{let t=0,a=1;while(x){t+=a*(x%b);a=-a;x=Math.floor(x/b);}return t;};
let parse=0,transport=0,glue=0;
for(const b of BITS){
 const H=[0,1];for(let j=2;j<=10;j++)H[j]=(b-1)*H[j-1]+b*H[j-2];const X=b**5, seen=new Set();
 for(let u=0;u<X;u++){let v=0,y=u+1;while(y%b===0){y/=b;v++;}const str=u.toString(b).padStart(5,"0");let i=0;for(;i<str.length;)i+=Number(str[i])===b-1?2:1;if((i===str.length)!==(v%2===0))throw Error("parse");parse++;if(v%2)continue;const n=(b*u+S(u,b))/(b+1);let raw=0;for(let j=0;j<str.length;j++)raw+=Number(str[4-j])*H[j+1];if(n!==raw||n<0||n>=H[6]||seen.has(n))throw Error("bijection");seen.add(n);
  for(const [m,C] of [[1,0],[2,(b-1)**2],[2,b*(b-1)]]){const A=b+1,L=b**(m+1), t=(-1)**(m+1)*S(u,b),p=C+(L*u-t)/A,x=A*p+t-A*C,M=b**(m+v+2),j=y%b;if(!Number.isInteger(p)||x!==L*u||S(x,b)!==t||mod(x-L*(j*b**v-1),M))throw Error("inverse");transport++;}
 }
 if(seen.size!==H[6])throw Error("miss");
 for(let m=1;m<=2;m++)for(let v=0;v<=2;v+=2){const M=b**(m+v+2),unitsM=Array.from({length:M},(_,t)=>t).filter(t=>gcd(t,M)===1);
 for(const q of qs){const d=gcd(q,M),dist=Array(d).fill(0);for(const x of unitsM)dist[x%d]++;for(let r=0;r<q;r++)if(gcd(r,q)===1){const count=dist[r%d],ratio=phi(d);if(count*ratio!==unitsM.length)throw Error("residue mass");glue++;}}
 }}
return {parse,transport,glue};
```
