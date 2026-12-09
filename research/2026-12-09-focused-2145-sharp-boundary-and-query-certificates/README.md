# ProofBridge: sharp boundary and query certificates

December 9, 2026, 21:45 UTC. Hand arguments and independent finite replays; no new Lean certification or twin-prime lower bound.

## P1: make the arbitrary-depth rule concrete

1. **A. Cubic input.** For the recurring [Chang–Verwee](https://arxiv.org/html/2610.10026v2#S6) example h=(2,3,1), β is the positive root of X³−2X²−3X−1 and the blocks are 0, 1, 02, 12, 22, 032, read from the low end. The arithmetic lattice generators lift to β²−2β−3 and β−2. Use the [previous contact proof](https://github.com/Sodelin/Research-Commons/blob/ba186191be44c4f4417e94f9fe8e326bbd302517/research/2026-12-09-focused-2130-source-rules-and-information-limits/README.md).
2. **B. Finite, conservative envelope.** The rational bracket (3.079595,3.079596) follows by substitution in the defining polynomial (increasing there). Write the other root α=σ+iτ with σ=(2−β)/2, |α|²=1/β and .1825<τ<.1827. Digit differences are at most 3, so true contact gives stable carry modulus <7. The lattice generator evaluations have moduli <3 and real determinant modulus >1.6 by the same bracket, so any initial neighbor shift has both coefficients of absolute value <14. Its expanding carry is <30 initially and thereafter by contraction. For carry u+vβ+wβ², the imaginary part of its stable evaluation gives |v+2σw|<38.36. Subtracting the real stable evaluation from its expanding evaluation gives (β−σ)(v+2σw)+(β²−2σβ+1/β)w, hence |w|<14, |v|<54, |u|<40. The integer strips in the replay are rounded outwards from these estimates. Enlarging the envelope cannot manufacture genuine live contacts: any infinite bounded path forces stable equality.
3. **C. Exact answer.** All 6 one-block and 36 two-block cylinders touch. Exactly 196 of 216 three-block and 941 of 1,296 four-block cylinders touch. Minimum digit budget for a safe complete cylinder is four. Precisely four words achieve it, namely (0 or 1) | 0 | 0 | (0 or 1). There are 59 reachable deterministic subsets including the dead subset. The integer replay at the end also gives exact surviving mass by digit budget; no growing prime estimate is inferred.

   **Exact decay law.** Let A_d count unsafe complete words of total digit length d. The replay certifies its generating function with numerator `1−3z+6z²−4z³+7z⁴−6z⁵+5z⁶+2z⁷−5z⁸+z⁹` and denominator `(1−z)²(1−3z+2z²−z³)`. The residual of this identity vanishes for 235 consecutive indices from d=10 onward. A linear transfer state of dimension at most 177 stores three consecutive vectors on the 59 subset states, so Cayley–Hamilton extends those zero residuals to all d. The digit-budget failure probability for D≥1 has terms with coefficients `[A_D,3A_(D−1)+A_(D−2),A_(D−1)]` against β⁻ᴰ, β⁻⁽ᴰ⁺¹⁾, β⁻⁽ᴰ⁺²⁾, respectively, counting unfinished blocks. Let p be the positive real root of p³=p+1 (the plastic constant). The unique smallest-modulus pole is simple at z=1/(1+p); the numerator is positive there by interval substitution z∈(.4301,.4302). Algebra gives β=p²+p. Therefore the exact exponential root rate of Haar failure is (1+p)/β=1/p, about 0.754878 per digit. This is a Haar rate, not a prime frequency.

## P2: the odd coefficient changes which information is available

4. **A. Different local space.** For odd a in β²=aβ+2 there are two dyadic roots, only one contracting. Therefore the even-a norm sensor does not carry over: the full dyadic norm also uses the omitted noncontracting component. Use the contracting coordinate in the [fixed P2 model](https://github.com/Sodelin/Research-Commons/blob/7eccbd148a5aba39e28eb6becb0cd5000178c8f1/research/2026-12-09-chang-verwee-problem2/README.md), not the rank-two even model.
5. **B. Physical low bits do not replace the contracting bits.** In the canonical solenoid (real × dyadic)/diagonal integers, a character has dyadic rational real frequency from its annihilation on diagonal 1; if that real frequency is zero, the local character is trivial since integers are dense. On the integer orbit, nonzero real frequencies contribute irrational phase even after adding a physical dyadic character. The resulting joint Haar measure factors. Thus even all physical dyadic bits are independent of the stable digit-coding point in this model.
6. **C. Precision law.** Let |α|=2/β, M be the target literal depth, j the contracting bits after correction to the real section, and δ the real mesh (δ=0 for exact real observation; otherwise up to fixed bounded mesh size). Optimal Haar success has order β⁻ᴹ 2^min(j,M)/(δ+|α|ᴹ). A stopping cylinder of length M or M+1 has mass comparable to β⁻ᴹ, real support of length O(|α|ᴹ), real density O(2⁻ᴹ), and one local coset of modulus 2 to its stopping length. The largest per-cylinder contribution in one observation cell gives the upper bound; summing squared contributions and using Cauchy–Schwarz across the cells intersecting each cylinder gives the lower bound of the same order. Section splits cost bounded factors. Exact real but no contracting bits gives Θ(2⁻ᴹ); M contracting bits give constant success with exact real. No prime precision law.

## P3: exact minimum maximum harmonic

7. **A. Setup.** In the previous calibrated bounded-deficit problem, let C_p=B/p^a_p. For known H≥1 and a zero anchor, the optimum maximum queried index is max over nonanchor p of N_p, where N_p=C_p^H if a_p=1, and N_p=C_p^(H+1)p^(a_p−1) otherwise.
8. **B. Lower bound at a single change.** Take all other deficits zero. At p compare adjacent deficits d−1,d, with d=H if a_p=1 and d=a_pH+1 otherwise. A distinction requires level k with a_p k−v_p(n)=d and v_q(n)≥a_q k for all q≠p. The smallest such index is C_p^ceil(d/a_p) p^(a_p ceil(d/a_p)−d)=N_p. Adaptivity cannot distinguish inputs with identical answers below that height.
9. **C. Attainment without sacrificing the query-count order.** Read quotient q_p=floor(Δ_p/a_p) at n=C_p^H, since all other coordinates are at least H. Test remainder ≥r by reading n=C_p^(q_p+1)p^(a_p−r) and checking exponent at least q_p+1. Binary search uses at most 1+ceil(log₂a_p) queries per coordinate and never exceeds N_p. This is sharp for exact calibrated observations, not noisy measurements.

## Twin A: exact unsigned factor aggregation on real centers

10. **A. A single cut for both arms.** For even centers n>2 with n+1≤X+1 and both arms y-rough for y=floor((X+1)^(1/3)), let G(n)=gcd(n²−1,∏_{y<p≤floor(sqrt(n+1))}p). Every composite arm has exactly one distinct smaller prime factor, including squares, because three factors counted with multiplicity would exceed X+1.
11. **B. No left-boundary alias.** If a prime divisor p of n−1 satisfied n−1<p²≤n+1, odd parity forces p²=n+1, so p divides 2, a contradiction. Thus the common right-arm cap does not give false marks on the left. Arms are coprime, so ω(G) is exactly the number of composite arms, in {0,1,2}.
12. **C. Joint rather than marginal.** The twin count on this set equals N−Σω(G)+Σ binom(ω(G),2). The last sum can use the unsigned congruence n²=1 mod pq with p<q and n≥q²−1. Same-arm signs cannot occur on the actual rough set, by the unique-small-factor result. This reduces bookkeeping, not the error of the genuinely joint estimate.

## Twin B: the source's multi-tag maxima

13. **A. Refined range.** For r≥4 and largest tag exponent ≤1/5, use the first-three-tag alternative in [Lichtman (3.15) and Prop. 5.4](https://arxiv.org/pdf/2109.02851#page=24) rather than Θ(t₁) alone. Near a common exponent η, its available ceiling is max((3−η)/5,Θ(η),Θ(2η),Θ(3η)); compare to (r+2)η and retain strict margin for separated bands.
14. **B. Explicit gains.** Four tags now reach η<1/10 by Θ(2η); six tags reach η<2/27 by Θ(3η). The combined Dwell inequalities are unchanged. These are sufficient ranges for the fixed-even-shift sieve, not necessary bounds or a statement that the remaining factor is prime.
15. **C. Next source audit.** A stronger proposed use would sieve the quotient beyond every band so the tags are literally the smallest factors. This requires sorting tag and tail bins while preserving programmed factorability, and bounding repeated-prime collisions in the supported moduli. Keep that interleaved variant separate from the disjoint-band theorem here; no claim about a prescribed phase for the prime arm.

## Cross-field: the exact cost of a sparse binary observation

16. **A. Four readings suffice.** For a translated binary Thue–Morse span N=2^j edges, read endpoints t₀,t_N; when they match, the previous equal-count analysis makes the entire ordered pair table unique. Otherwise read t₂. If t₂≠t₀, then t₁≠t₀ iff start is even (read t₁); if t₂=t₀, then t₃≠t₀ iff start is even (read t₃). The odd-start direction in the second test uses that an alternating four-run at odd start would need three identical parent symbols, impossible. With phase and endpoint bits known, the whole table follows.
17. **B. Three fail at every span N≥4.** For j≥3 restrict to 24 legitimate factors with start offset r=0,…,5 in a two-block concatenation, independently complementing each length-N block (all parent pairs occur). A query at position i≤N−6 is determined by a six-letter Thue–Morse word, all of which come from two consecutive aligned length-eight blocks. For i=N−h with h=0,…,5 use the identity t(N−1−s)=t(s) xor (j mod 2) before the wrap, and literal t(r−h) afterward. Thus every query column lies in one fixed list of 22 columns for each exponent parity. Allowing the entire list only helps the decoder. The exact decision-tree recurrence in the replay rules out depth 3 for both lists. At j=2 use all 16 legitimate rows and all five positions; depth 3 again fails. At j=1 just read the whole length-three factor; five distinct output tables require three binary reads.
18. **C. Result and transfer.** Worst-case adaptive symbol complexity is exactly 4 at every dyadic span at least 4, and 3 at span 2. The finite certificate is over *query types*, not a test of finitely many lengths. This is a fully discrete observation-loss example rather than a claim about all tomography models.

19. **Overview.** The cube-root sieve admits an exact unsigned compression but still needs its joint term; the cubic boundary and binary tables each admit a finite arbitrary-depth observation rule.
20. **Next move.** Distill the cubic transition polynomial or spectral radius; check which quantitative sampling theorem can handle the graph outputs. Keep the odd/even local information maps distinct, and test other substitutions by reducing query types before collecting more lengths.

## Replays
`new Function(body)()` returns the listed counts with no external dependencies.

### Cubic contact graph
```js
const B=['0','1','02','12','22','032'], T=[[[0,0],[0,1],[0,2],[1,0],[1,1],[2,1]],[[2,0]],[[3,1]]];
const ok=(u,v,w)=>Math.abs(1000*u-540*v+258*w)<=7100&&Math.abs(1000*v-1080*w)<=39000&&Math.abs(1000*u+3080*v+9484*w)<=32000&&Math.abs(u)<=60&&Math.abs(v)<=70&&Math.abs(w)<=22;
const A=[], map=new Map, adj=[];
function id(s){let k=s.join();if(!map.has(k)){map.set(k,A.length);A.push(s)}return map.get(k)}
let init=[];for(let a=-20;a<=20;a++)for(let b=-20;b<=20;b++)if((a||b)&&ok(-3*a-2*b,-2*a+b,a))init.push(id([-3*a-2*b,-2*a+b,a,0,0]));
for(let i=0;i<A.length;i++){const[u,v,w,s,t]=A[i],R=adj[i]=[];for(let[a,x]of T[s])for(let[b,y]of T[t]){let f=u-a+b;if(ok(v-3*f,w-2*f,f))R.push([a,id([v-3*f,w-2*f,f,x,y])])}}
const rev=A.map(()=>[]),out=adj.map(r=>r.length),kill=[];
adj.forEach((r,i)=>{if(!r.length)kill.push(i);for(let[,j]of r)rev[j].push(i)});for(let s=0;s<kill.length;s++)for(let i of rev[kill[s]])if(--out[i]===0)kill.push(i);
function step(I,w){for(let c of w){let J=new Set;for(let i of I)for(let[a,j]of adj[i])if(a===+c&&out[j])J.add(j);I=[...J]}return I.filter(i=>A[i][3]===0).sort((a,b)=>a-b)}
let roots=init.filter(i=>out[i]);let dep=[[[],roots]],stats=[];
for(let n=1;n<=4;n++){dep=dep.flatMap(([W,I])=>B.map(b=>[[...W,b],step(I,b)]));if(n<=3&&dep.some(([W,I])=>W.join('').length<=4&&!I.length))throw Error('earlier');stats.push(dep.filter(x=>x[1].length).length)}
const S=[],Ix=new Map(),tr=[];
function setId(I){let k=I.join();if(!Ix.has(k)){Ix.set(k,S.length);S.push(I)}return Ix.get(k)}
setId(roots.sort((a,b)=>a-b));for(let i=0;i<S.length;i++)tr[i]=B.map(b=>setId(step(S[i],b)));
let rows=[];for(let D=1;D<=8;D++){let cnt=[0,0,0];function run(i,j){if(!S[i].length)return;if(j===D){cnt[0]++;return}for(let b=0;b<B.length;b++){let k=j+B[b].length;if(k>D)cnt[k-D]++;else run(tr[i][b],k)}}run(0,0);rows.push(cnt)}
const N=[1n,-3n,6n,-4n,7n,-6n,5n,2n,-5n,1n], D=[1n,-5n,9n,-8n,4n,-1n];
const V=Array.from({length:245},()=>S.map(()=>0n));V[0][0]=1n;
for(let d=0;d<=244;d++)for(let i=0;i<S.length;i++)if(S[i].length)for(let b=0;b<B.length;b++){let k=d+B[b].length,j=tr[i][b];if(k<=244&&S[j].length)V[k][j]+=V[d][i]}
const C=V.map(row=>row.reduce((a,b)=>a+b,0n));
for(let d=0;d<=244;d++){let z=D.reduce((s,x,k)=>s+x*(C[d-k]||0n),0n);if(z!==(N[d]||0n))throw Error('coefficient '+d)}
return [init.length,A.length,adj.flat().length,A.length-kill.length,roots.length,S.length,stats,dep.filter(([W,I])=>W.join('').length===4&&!I.length).map(([W])=>W.join('|')),rows];
```

The first rows for the failure probability by D digits give coefficients for β⁻ᴰ, β⁻⁽ᴰ⁺¹⁾, β⁻⁽ᴰ⁺²⁾. Unfinished blocks count as not yet certified.

### Binary query lower bound
```js
function tm(n){let t=0;while(n){t^=n&1;n>>=1}return t}
function check(j){
 const N=2**j,R=[];for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let r=0;r<(j===2?4:6);r++)R.push([a,b,r,a===b?0:1+2*(r%2)+(a^tm(r))]);
 let labels=[0,0,0,0,0],cols=new Set;
 R.forEach((v,k)=>labels[v[3]]|=1<<k);
 function add(fn){cols.add(R.reduce((m,v,k)=>m|(fn(...v)<<k),0))}
 if(j===2)for(let i=0;i<=N;i++)add((a,b,r)=>(r+i<N?a:b)^tm((r+i)%N));
 else {
 for(let q=0;q<8;q++)for(let u=0;u<2;u++)for(let v=0;v<2;v++)add((a,b,r)=>a^(q+r<8?u:v)^tm((q+r)%8));
 for(let h=0;h<6;h++)add((a,b,r)=>r<h?a^tm(h-1-r)^(j%2):b^tm(r-h));
 }
 const memo=new Map();
 function can(mask,d){let k=labels.filter(l=>l&mask).length;if(k<=1)return true;if(!d||k>2**d)return false;let key=mask+','+d;if(memo.has(key))return memo.get(key);let ans=[...cols].some(c=>{let y=c&mask,n=mask^y;return y&&n&&can(y,d-1)&&can(n,d-1)});memo.set(key,ans);return ans}
 return [cols.size,can((1<<R.length)-1,3)];
}
return [check(2),check(3),check(4)];
```
Expected output: [[5,false],[22,false],[22,false]]; the latter two rows test exponent parity, not only those lengths.
