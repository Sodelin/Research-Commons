# ProofBridge: Tribonacci, sparse noise recovery, and separated spectra

December 9, 2026, 22:15 UTC. Scoped hand proofs, exact finite certificates and source transfers; no new Lean verification, novelty claim, or twin-prime lower bound. [Previous round](https://github.com/Sodelin/Research-Commons/blob/299b9daddffb4381caafe1c45edb247d8846fad0/research/2026-12-09-focused-2200-prime-sampling-and-sharp-noise/README.md).

## P1: the Tribonacci boundary stopping recurrence

1. **A. Finite carry input.** For h=(1,1,1), legal complete blocks are 0, 01, 011, and the carry update sends (u,v,w) to (v−U,w−U,U) with U=u−a+b. The arithmetic-neighbor shifts lift to Aβ⁻¹+B(β−1) by [Chang–Verwee §6.1](https://arxiv.org/html/2610.10026v2#S6.SS1). The exact rational root bracket (1.839286,1.839287) gives the other root with real part (1−β)/2 and modulus β⁻¹/². For true contacts the contracting carry norm is <3.81. The two stable generators each have norm <2 and real determinant modulus >2; since the initial stable shift has norm <3.81, |A|,|B|≤10 is conservative. Their expanding evaluations then give |carry(β)|<14; the update preserves that bound. Recovering coefficients from imaginary stable, real stable, and expanding evaluations places carries inside the rounded rational strips in the replay. Independently, any infinite path confined to the strips yields stable equality by contraction.
2. **B. Exact integer enumeration.** The replay finds 28 initial candidate states, 256 reachable carry/grammar states, 380 labelled edges, 18 live states, 6 live starts and 14 projected subsets including empty. Unsafe complete cylinders at block depths 1–4 number 3,9,21,45. The unique shortest safe complete word is 000 (three singleton blocks). If A_d counts unsafe words of exact digit length d, its generating function is (1+z²−z³+z⁴+z⁵)/[(1−z)(1−2z³−z⁴)]. The 239 checked zero residuals from index 6 witness the infinite recurrence by the transfer-state dimension bound 3·14=42.
3. **C. Asymptotic and attribution.** Stopping mass at D digits has coefficients [A_D,A_(D−1)+A_(D−2),A_(D−1)] at precision exponents D,D+1,D+2 (negative indices zero). The dominant simple pole yields decay of order (μ/β)^D, where μ>1 satisfies μ⁴−2μ−1=0. Positivity and uniqueness of the dominant pole follow from the nonnegative primitive renewal steps of lengths 3 and 4. The same μ occurs in [Thuswaldner's classical boundary theorem](https://www.numdam.org/item/JTNB_2006__18_2_487_0.pdf#page=49); this comparison does not prove the windows identical. No new prime-sampling claim for Tribonacci is used here.

## P2: sharp boundary-tube volume in the odd quadratics

4. **A. Prune before estimating.** In the [pinned exact overlap graph](https://github.com/Sodelin/Research-Commons/blob/d5a1f9851b1e2e3d542a7a5006d7b8596cb3f873/research/2026-12-09-chang-verwee-problem2/README.md#exact-overlap-and-terminal-window-boundary), retain nonzero vertices with infinite nonzero continuation by deleting dead ends, retaining repeated digit labels. For odd a=3 the finite replay leaves eight such rows, each with two labelled continuations; the recurrent carry pair is (−2,1)↔(2,−1), with the respective flags (0,1) and (1,0). For odd a≥5 use the pinned classification; at the seed (2,0) the alternative e=a in e−d=a−2 is forbidden by the second flag (also after first departure from zero). On the recurrent step, d−e=a−1 permits precisely (a−1,0) and (a,1), with reflection on the other step. Hence the viable branching is two, not the old raw graph estimate.
5. **B. Matching geometric orders.** Coarsen by an anisotropic tube with real resolution |α|^r and dyadic scale 2^−r. Every contact label cylinder has mass O(β⁻ʳ); thickening it by a fixed multiple of those scales costs only a constant factor, by the real interval times local coset bound. Every boundary point meets a translated tile by compactness and interior disjointness. Conversely, follow binary choices from a nonzero viable seed: they have distinct first-row digits (the second digit is determined once the target carry and first digit are fixed), giving order 2^r distinct first-row prefixes that each reach a contact. Close each prefix in at most one extra digit to get disjoint positive Haar cylinders of mass ≫β⁻ʳ within a fixed-scale tube. Thus the tube mass is Θ_a((2/β)^r).
6. **C. What is sharp.** This is sharp for the geometric boundary neighborhood at fixed comparable resolutions. For a particular aligned dyadic/real observation grid it implies a matching-order *upper* bound for unresolved mass, not an automatic lower bound on decoder stopping time or on actual prime sample errors.

## P3: sparse sensing at the calibrated noise threshold

7. **A. Read far fewer harmonics.** In the bounded-deficit model keep the calibrated signed Fourier observations and the optimal height N*. At each n<N* different signed exponent levels are separated by at least (B+1)exp(−cn²), which exceeds the worst-pair separation G* for sufficiently large H by a Gaussian factor. Decode those exponents and run the old quotient/remainder strategy.
8. **B. Only one delicate comparison.** If the maximizing coordinate has a_p≥2, a query at N* occurs only in a remainder check with known quotient H and threshold r=1; its possible exponents H,H+1 are separated by exactly G*. If a_p=1, first query C_p^(H−1) to resolve all quotient values below H−1; only if needed query N* to separate H−1 from H. For every ε<G*/2 this uses at most r+Σ ceil(log₂a_p)+1 adaptive queries and attains the minimum guaranteed height. At ε≥G*/2 the previous all-harmonic indistinguishability persists.
9. **C. Asymptotic calibration.** With known B and gain magnitude bounded above and away from zero, harmonics 1 and B+1 have exponent zero and their magnitudes estimate c and gain to O(ε). Harmonic 2 has discrete separated magnitude levels and, together with harmonic 1 and the corrected sign, fixes the phase to O(ε) in this fixed-parameter range. At high n the resulting coefficient error is Gaussian suppressed even after the n² calibration loss. The asymptotic noise threshold is therefore unchanged up to a vanishing relative margin. This is not an exact finite threshold for arbitrary unknown calibration.

## Twin A: polynomial product cutoff for the actual unsigned count

10. **A. Go below a constant fraction of U.** Keep unsigned mark pairs with product ≤D=U^(1−δ), 0<δ≤.05, in the exact cube-root-rough identity. Missing rows force both smaller prime factors >U^(1/2−δ), since each is ≤√U.
11. **B. A finite count interval.** For each left mark p, sieve the cofactor a and pa+2 over a containing interval of length O(U/p), with a fixed small positive-power cutoff. The two forms have distinct roots away from 2p, so the dimension-two upper sieve contributes O(U/(p log²U)); uniformity follows from p≈U^(1/2+O(δ)) and a cutoff with polynomial slack for remainders. The prime reciprocal sum on that range is O(δ+1/log U), yielding PP_D≤PP≤PP_D+O((δ+1/log U) U/log²U).
12. **C. Why saving both bands is not free.** Fixing both marks on a slice pq≈U^(1−t) gives affine cofactor progressions of length O(U^t). The direct two-form sieve then pays (t log U)⁻², absorbing the apparent two-band power of δ on t comparable to δ. This is a limitation of that termwise bound, not a theorem against coupled averaging or a proof PP_D is positive.

## Twin B: genuinely separated smallest factors

13. **A. Control merged leading labels.** Use a fixed nonzero even shift, independent ordered tag exponents t₁>⋯>tᵣ, quotient cutoff u>t₁, and tail distribution budget L>2u, all measured as powers of X. The sorted [Lichtman construction](https://arxiv.org/pdf/2109.02851#page=24) needs total level B=max(L+Σtᵢ, maxⱼ(Σ_{i<j}tᵢ+2tⱼ)). For r≥4 and u<.2, the merged top pair has sum S₂ between t₁+t₂ and u+max(t₁,min(u,(L−u)/2)): two tail labels satisfy v₁+2v₂≤L; one tag and one tail give ≤t₁+u; two tags satisfy their own upper bound.
14. **B. A continuous sufficient rule.** On the pair-sum interval, Θ is the concave tent of (3.14), so its minimum is at an endpoint. If B is below that minimum, the Θ(S₂) branch of (3.15) suffices uniformly over the merge, even if Θ(t₁) or using the crude S₂≤2u would not. Strict inequalities absorb small changes of the band widths and binning.
15. **C. Concrete actual range.** Take t=(.13,.10,.055,.0215), u=.135, L=.271. Then B=231/400=.5775 and S₂∈[.23,.265], hence min Θ=347/600=.578333…, a margin 1/1200. For sufficiently small fixed band widths, the shifted arm has its four smallest primes in these four bands with all remaining factors >X^.135. Apply the prior interleaving proof and square exclusion. This gives ≫H/log²X rows on dyadic windows H≥X/log^K X for fixed K, from the source's arbitrary logarithmic discrepancy savings at both endpoints. The residual factor count is between one and five, not a certified prime. No prescribed prime phase.

## Cross-field: where arbitrary lengths genuinely cost information

16. **A. Exact count from a signed digit sum.** Let a(x)=Σ_i(−1)^i digit_i(x) in binary. Counting increments with odd valuation up to x and exchanging finite sums gives A(x)=Σ_{v≥1}(−1)^(v+1) floor(x/2^v)=(x−a(x))/3. Thus the equal-edge count on a span N starting at n is E(n,N)=A(n+N)−A(n).
17. **B. A length family requiring growing reads.** At N=(4^k−1)/3, a(N)=k and a(2N)=−k give E(N,N)−E(0,N)=k. Moving the start one step changes the count by at most one, so it realizes at least k+1 outputs. A binary adaptive decision tree requires at least ceil(log₂(k+1))=Ω(loglog N) probes on these lengths. This nearly exhausts cardinality arguments: with K=ceil(log₂(N+1)), each exact odd valuation below K changes its count by at most one between translations, and higher valuations contribute at most one total. There are only O(log N) possible outputs at any fixed N.
18. **C. Non-dyadic does not by itself imply growth.** At N=2^k−1, cover the edge span by two dyadic spans of length 2^(k−1) with one overlapping edge. Subtract the shared edge count; four endpoints suffice. The remaining query question needs the structure of allowable symbol probes, not just output counting.

19. **Overview.** Today’s separations are concrete: matching boundary mass does not certify a particular grid's behavior; a sharp noise threshold need not require dense readings; and the choice of length or factor scale can change what a source rule reveals.
20. **Next move.** Compare exact boundary recurrences across cubic coefficient regions, or transfer the Tribonacci tail with explicitly matched prime errors. On the arbitrary-span problem, look for lower bounds using which input positions can distinguish outputs, rather than counting outputs again.

### Exact Tribonacci replay

```js
const B=['0','01','011'],T=[[[0,0],[0,1],[0,2]],[[1,0]],[[1,1]]];
const ok=(u,v,w)=>Math.abs(1000*u-420*v-191*w)<=3900&&Math.abs(1000*v-839*w)<=6500&&Math.abs(1000*u+1839*v+3383*w)<=15000&&Math.abs(u)<=30&&Math.abs(v)<=30&&Math.abs(w)<=15;
const A=[], map=new Map, adj=[];
function id(s){let k=s.join();if(!map.has(k)){map.set(k,A.length);A.push(s)}return map.get(k)}
let init=[];for(let a=-10;a<=10;a++)for(let b=-10;b<=10;b++)if((a||b)&&ok(-a-b,-a+b,a))init.push(id([-a-b,-a+b,a,0,0]));
for(let i=0;i<A.length;i++){const[u,v,w,s,t]=A[i],R=adj[i]=[];for(let[a,x]of T[s])for(let[b,y]of T[t]){let f=u-a+b;if(ok(v-f,w-f,f))R.push([a,id([v-f,w-f,f,x,y])])}}
const rev=A.map(()=>[]),out=adj.map(r=>r.length),kill=[];
adj.forEach((r,i)=>{if(!r.length)kill.push(i);for(let[,j]of r)rev[j].push(i)});for(let s=0;s<kill.length;s++)for(let i of rev[kill[s]])if(--out[i]===0)kill.push(i);
function step(I,w){for(let c of w){let J=new Set;for(let i of I)for(let[a,j]of adj[i])if(a===+c&&out[j])J.add(j);I=[...J]}return I.filter(i=>A[i][3]===0).sort((a,b)=>a-b)}
let roots=init.filter(i=>out[i]);let dep=[[[],roots]],stats=[],safe=[];
for(let n=1;n<=4;n++){dep=dep.flatMap(([W,I])=>B.map(b=>[[...W,b],step(I,b)]));stats.push(dep.filter(x=>x[1].length).length);safe.push(...dep.filter(([W,I])=>W.join('').length<=3&&!I.length).map(([W])=>W.join('|')))}
const S=[],Ix=new Map(),tr=[];
function setId(I){let k=I.join();if(!Ix.has(k)){Ix.set(k,S.length);S.push(I)}return Ix.get(k)}
setId(roots.sort((a,b)=>a-b));for(let i=0;i<S.length;i++)tr[i]=B.map(b=>setId(step(S[i],b)));
let rows=[];for(let D=1;D<=8;D++){let cnt=[0,0,0];function run(i,j){if(!S[i].length)return;if(j===D){cnt[0]++;return}for(let b=0;b<B.length;b++){let k=j+B[b].length;if(k>D)cnt[k-D]++;else run(tr[i][b],k)}}run(0,0);rows.push(cnt)}
const N=[1n,0n,1n,-1n,1n,1n], D=[1n,-1n,0n,-2n,1n,1n];
const V=Array.from({length:245},()=>S.map(()=>0n));V[0][0]=1n;
for(let d=0;d<=244;d++)for(let i=0;i<S.length;i++)if(S[i].length)for(let b=0;b<B.length;b++){let k=d+B[b].length,j=tr[i][b];if(k<=244&&S[j].length)V[k][j]+=V[d][i]}
const C=V.map(row=>row.reduce((a,b)=>a+b,0n));
for(let d=0;d<=244;d++){let z=D.reduce((s,x,k)=>s+x*(C[d-k]||0n),0n);if(z!==(N[d]||0n))throw Error('coefficient '+d)}
return [init.length,A.length,adj.flat().length,A.length-kill.length,roots.length,S.length,stats,safe,rows];
```
Expected output: seeds/reachable/edges/live/live seeds/subsets = 28/256/380/18/6/14; unsafe totals 3,9,21,45; only safe word of length at most three = 0|0|0. The last array returns the three overshoot coefficients for each digit budget 1–8.
