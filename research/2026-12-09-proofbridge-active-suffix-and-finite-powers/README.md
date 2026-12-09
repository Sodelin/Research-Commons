# Four scoped continuations: active suffixes, prescribed power obstructions, graph cores, and complex evaluation

December 9, 2026. Hand work and exact controls developed and checked in ChatGPT with substantive AI assistance under the Research Commons steward’s direction. No claim of Lean verification, priority, or external submission.

## 1. Full fixed-suffix maximum in the base-6 test

In the base-6 010101 problem with one fixed appended suffix 10101 and actual stride \(8·6^5\), the maximum among starts in that suffix fiber is exactly **34,991 terms** for every modulus m≥2. This is the specified padded convention and a fixed-suffix theorem, not an unrestricted maximum. The [previous result](https://github.com/Sodelin/Research-Commons/blob/68a966ebd6fffdd83f7cadf09d1d506b40b7e52b/research/2026-12-09-proofbridge-suffix-and-order-obstructions/README.md#1-an-active-suffix-destroys-the-only-double-collapse-phase) only closed the phase n≡4 mod8.

Write n for the variable prefix, q=floor(n/6), t=floor(n/36), W=46656 and s=1333.
- Residues 1,3,7 mod8 have no varying suffix flags and no n-spike. In q they visit three of every four residues and retain every q-spike q≡s mod W. The outgoing cut of a q-spike is forced because q+1 or q+2 has the same next prefix floor(q/6) and no direct spike. A full open interval between consecutive q-spikes has W−1−W/4=34991 samples. For the incoming cut, the only extra possibility is phase 7, if the predecessor is skipped, the modulus is 2, and the next-prefix difference cancels the direct spike. At q=pW+s, this difference is 1 only if \(1296p+37\equiv s\pmod W\), i.e. p≡1 mod36: the next-prefix integer changes from an ending immediately before a direct spike to the spike, with no deeper-prefix change. But the corresponding long interval in t then runs from residue 222 to 7998, including sampled t=1333 and 1334 where the counts differ by one. So there is no monochromatic long interval extended by its closing spike. The interval between 2W+s and 3W+s is an exact witness on each odd phase; t runs from 15774 to 23550 and neither it nor its further quotients hit a relevant spike.
- Residue 5 retains direct n-spikes every W/8 steps. A q-spike is suppressed and t is unchanged on the outgoing step n→n+8 at any direct spike, so a run is at most W/8.
- For even residues direct n-spikes are absent. In every three consecutive full t-blocks there is a block untouched by the q-spike and the two deeper suffix flags: q-spikes are separated by W prefix integers and nested suffix flags lie in n≡6 mod216. A full untouched block has both values of the [6|n] flag, so cannot lie in a monochromatic run. Any run touches at most four blocks, each with ≤5 samples. This includes the formerly singled-out phase 4 and is far below 34,991.

The replay checks all 104,973 maximizing samples and the six adjacent endpoints.

```js
const b=6,scale=b**5,w=1333;function C(n){const z="0"+n.toString(6);let k=0;for(let i=0;i+6<=z.length;i++)k+=z.startsWith("010101",i);return k;}let count=0,out=[];for(const L of [567881,567883,567879]){const y=[];for(let i=-1;i<=34991;i++){const n=L+8*i,r=C(n*scale+w);if(r!==(i===-1||i===34991?1:0))throw Error([L,i,r]);if(i>=0&&i<34991)count++;else y.push(r);}out.push([L,L+8*34990,y]);}if(count!==104973)throw Error();return {count,out};
```

## 2. Infinitely many width families excluding any prescribed finite set of prime exponents

Fix any finite set \(\mathcal Q\) of odd primes. There are infinitely many distinct outer-width constructions as in the [nested-order obstruction](https://github.com/Sodelin/Research-Commons/blob/f498388fdaf37cc816176abc1d445b046ed60d79/research/2026-12-09-proofbridge-digits-orders-graphs/README.md#2-a-reproducible-family-of-higher-order-prime-conflicts) such that every positive central width is excluded for every exponent in \(\mathcal Q\), as well as for squares. This is not a single construction excluding all unbounded exponents.

Fix for example p=13 and \(d_p=\operatorname{ord}_p2=12\), or any p>3 with 6|d_p. By Dirichlet choose an auxiliary prime ℓ>2^d_p, congruent to −1 mod p and 1 modulo each \(q∈\mathcal Q\setminus\{p\}\). Put \(N_s=d_pℓ p^s\). All prime divisors r of \(Φ_{N_s}(2)\) are primitive, with order N_s. To verify this, if d=ord_r2 divides n, Möbius inversion and LTE give \(v_r(Φ_n(2))=λ_r\) at n=d, 1 at n=d r^k, k≥1, and 0 at all other n (odd r; the value here is odd). Thus an imprimitive prime is the largest prime divisor of n, since every prime dividing d divides r−1. At n=N_s the only candidate is ℓ. Its order would divide d_p p^s, but p∤(ℓ−1), so would divide d_p. That would force ℓ≤2^d_p−1, a contradiction.

For each q∈\(\mathcal Q\), \(Φ_{N_s}(2)\) is not a perfect qth power when s is large. Indeed \(Φ_{N_s}(2)=P(2^{p^{s-1}})\), \(P=Φ_{d_pℓ p}\). If q≠p then q divides deg P (via ℓ−1). If q=p use \(P(X^p)\) at \(X=2^{p^{s-2}}\); the composed polynomial is still monic and squarefree. In either case a monic, squarefree polynomial of positive degree divisible by q cannot take qth-power values at sufficiently large positive integer arguments: its positive qth root has a rational polynomial part in the expansion at infinity, with bounded denominator at integer arguments, plus a nonzero term O(1/X) that eventually has fixed sign. If that remainder vanished identically, the original polynomial would itself be a qth power. The small nonzero remainder therefore cannot make the result an integer. All steps here concern an individual fixed polynomial for the target q.

It follows that for each target q there exists a primitive divisor \(r_q\) of the common value whose intrinsic exponent λ_(r_q) is not divisible by q. Choose h=(N_s/6)p^w with \(2λ_p+s+w\) a power of two, and write z=h+N_s t. Use the previous projective residue construction for each distinct r_q, choosing normalized ratio \(2^{d_p}\) modulo it. That target is allowed because h is not divisible by d_p. Combine the finitely many r_q conditions with the p-divisibility requirement by CRT. If e≡d_p mod N_s the p valuation is a power of two. Otherwise for each q the r_q valuation is exactly λ_(r_q), not divisible by q. All squares are ruled out mod 4. As s grows the common primitive orders grow and h grows. This avoids needing a supply of primes with λ_r=1, while leaving the all-exponents case open.

## 3. A fifth isolated core closes in graph problem #199

For [the original #199](https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture199.conjecture199), use the same necessary maximum-I and tight-edge Hall conditions as in the [preceding projection proof](https://github.com/Sodelin/Research-Commons/blob/68a966ebd6fffdd83f7cadf09d1d506b40b7e52b/research/2026-12-09-proofbridge-suffix-and-order-obstructions/README.md#3-a-fourth-chart-exclusion-in-graph-problem-199). This new active adjacency chart has 48 original degree colorings grouped into 22 classes under the three isolate permutations. The independent exact replay gives 536 projections, all passing max-I Hall and none passing tight Hall. This is a reduction for one core, not global closure.

```js
const A=[338,645,74,404,521,448,37,42,553,274],cases=[[267],[1035,2059,4107],[1283,2307,4355],[1289,2313,4361],[1290,2314,4362],[1291,2315,4363],[3075,5123,6147],[3082,5130,6154],[3083,5131,6155],[3331,5379,6403],[3336,5384,6408],[3337,5385,6409],[3338,5386,6410],[3339,5387,6411],[7171],[7178],[7179],[7427],[7432],[7433],[7434],[7435]].map(g=>[g,g[0].toString(2).split("1").length-5]);
const pop=x=>{let c=0;for(;x;x&=x-1)c++;return c;},ids=(n,x)=>Array.from({length:n},(_,i)=>i).filter(i=>x>>i&1);
const I=Array.from({length:1024},(_,s)=>s).filter(s=>A.every((a,i)=>!(s>>i&1)||!(s&a))),M=I.filter(s=>pop(s)>=3);
const count=[0,0,0,0],witness=[],T=[2,3,4,6,7,8,9,10,11],F=[[2,3],[2,6],[3,4],[3,7],[3,8],[3,10],[3,11],[4,9]];
for(const [[w],h] of cases){const C=A.map((a,i)=>6+(w>>i&1)-pop(a)),D=C.slice(),R=[];
function test(){count[0]++;if(!I.every(S=>R.filter(s=>s&S).length>=pop(S)))return;count[1]++;
for(let a=0;a<10;a++)for(const b of ids(10,A[a]))if(C[a]+C[b]===6){let U=A[a]^(1<<b);for(let s=U;s;s=(s-1)&U)if(R.filter(r=>(r>>b&1)&&(r&s)).length<pop(s))return;}
count[2]++;
const N=A.map((x,i)=>R.reduce((z,s,j)=>z|(s>>i&1?1<<(10+j):0),x)).concat(R);
for(let a=0;a<10;a++)for(const b of ids(10,A[a]))if(a<b){const L=ids(18,N[a]^(1<<b)),U=ids(18,N[b]^(1<<a)),owner=Array(18).fill(-1);let n=0;
function aug(x,f){for(const y of U)if((N[x]>>y&1)&&!(f[0]>>y&1)){f[0]|=1<<y;if(owner[y]<0||aug(owner[y],f)){owner[y]=x;return true;}}return false;}
for(const x of L)n+=aug(x,[0]);if(n<4+(w>>a&1)+(w>>b&1))return;}
count[3]++;const E=[];for(const a of T)for(const b of T)if(a<b&&(N[a]>>b&1))E.push([a,b]);if(JSON.stringify(E)!==JSON.stringify(F))throw Error("tree");witness.push([w,R.slice()]);
}
function dfs(j,l,h4){const sum=D.reduce((v,c)=>v+c,0);if(sum<3*l||sum>4*l||D.some(c=>c<0||c>l)||h4+l<h)return;if(!l){test();return;}for(let i=j;i<M.length;i++){const s=M[i];for(let k=0;k<10;k++)if(s>>k&1)D[k]--;R.push(s);dfs(i,l-1,h4+(pop(s)>=4));R.pop();for(let k=0;k<10;k++)if(s>>k&1)D[k]++;}}
dfs(0,8,0);}
if(count.join()!=="536,536,0,0"||cases.reduce((s,[g])=>s+g.length,0)!==48)throw Error(count);return {count,witness};
```

## 4. Artin evaluation: a holomorphic Chebyshev tail bound

For the fixed conductor-23 example this bounds a polynomial approximation, not an actual argument-principle count. Using the [eta product](https://www.math.u-bordeaux.fr/~hecohen/rennes2.pdf#page=5) framework, consider an exponential quadrature node \(e^{isZ}\) with |s|≤9, \(Z=(T-T_0)/2\), and \(|\Re Z|≤1, |\Im Z|≤1/4\). That box lies in the Bernstein ellipse R₁=7/4: semiaxes 65/56,33/56 and corner criterion \((56/65)^2+(14/33)^2<1\). On the larger Laurent circle R=8, \(|\Im((w+w^{-1})/2)|<4\). Thus the Chebyshev coefficient is bounded by \(2e^{36}8^{-k}\) from Cauchy's coefficient formula. On the small ellipse \(|T_k(Z)|≤(7/4)^k\), by the same Laurent representation and the maximum principle. The degree-64 tail bound per normalized node is therefore \(2e^{36}(7/32)^{65}/(1-7/32)<2^{-74}\). If each actual Bessel-type coefficient is enclosed within 2^−150, even counting the factor 2 gives an error ≤\(129(7/4)^{64}2^{-150}<2^{-78}\). The final Q and derivative errors must multiply these bounds by the outward actual weight and amplitude sums. The result is a single complex polynomial for contour use, not separate real-axis approximants. Actual coefficient enclosures and a contour margin are still required before deducing any zero count.
