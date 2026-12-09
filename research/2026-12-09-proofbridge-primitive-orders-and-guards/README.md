# ProofBridge: prime progressions, active suffix guards, primitive orders, and one graph core

December 9, 2026. Scoped hand work and exact checks with substantive AI assistance in ChatGPT under the Research Commons steward’s direction. No claim of priority, Lean verification, or external submission. The separate [six-way Chang–Verwee audit](https://github.com/Sodelin/Research-Commons/blob/fe6ad8dc45224041385ff4b84b1d4f23c754d30f/research/2026-12-09-chang-verwee-six-way-audit/README.md) answers the project questions and documents prior work.

## 1. The quadratic shrinking-window result also holds in reduced polylogarithmic progressions

The [P1 quadratic-unit slice](https://github.com/Sodelin/Research-Commons/blob/fe6ad8dc45224041385ff4b84b1d4f23c754d30f/research/2026-12-09-chang-verwee-six-way-audit/README.md#2-actual-p1-advance-all-fixed-quadratic-pisot-units-in-the-companion-family) yields \(\#\{p≤X:p≡a_0\bmod q_0,\ T(p)=W\}\sim β^{-m}\pi(X;q_0,a_0)\) uniformly for q₀≤(log X)^C, reduced a₀, and m≤(1/5−ε)log_β X, for fixed C,ε>0 and underlying quadratic unit. Here T(p) is the specified complete terminal word. This does not give a power-sized level of distribution or solve higher-degree P1.

Use the exact interval detector from the audit. In the additive projection onto the progression the nonzero character has frequency hα+j/q₀, with 1≤h≤X^(1/5). For every k≥1, \(\|k(hα+j/q_0)\|≥q_0^{-1}\|q_0 khα\|≥c/(q_0²kh)\). Dirichlet cutoff X^(3/5) thus gives rational denominator between \(cX^{2/5}q_0^{-2}\) and \(X^{3/5}\). The same [Vaughan estimate](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/plms.12520) and partial summation bound each prime sum by \(O(X^{4/5}(\log X)^{C+O(1)})\). Additive projection costs no further power of X. Erdős–Turán gives uniform interval discrepancy at the same scale up to another log power. Siegel–Walfisz makes the asserted main term at least X^(4/5+ε) divided by a fixed power of log X, enough for relative asymptotics. This also answers the potential boundary objection: complete-cylinder endpoints have negative α-coefficient in the stable ring, so nα never hits them for n≥0.

## 2. Portable active-suffix guard for P10

Take radix \(b=c(h-1)\), stride d=ch, c≥2,h≥3, and a fixed radix suffix for a padded digit-count motif of length at least three. A split of order i means a crossing occurrence with i digits in the high prefix. In a sampled residue R modulo d:
- assume direct n-spikes are absent and c|R;
- the single-digit split is active and gives flag [b|n] (the motif begins in zero); the two-digit split is inactive on this phase;
- let k be the number of phase-compatible higher active splits; assume k+2≤b.

Then every monochromatic run modulo m≥2 on this phase has length at most \((k+3)\lceil b²/d\rceil\). In k+2 consecutive full t-blocks, t=floor(n/b²), the physical span is at most b³. Each compatible higher split is a single congruence modulo b^i≥b³ and can therefore contaminate at most one block. A q-spike from q=floor(n/b) is a b-wide stripe aligned within one t-block and repeats every bW>b³, so contributes at most one more contaminated block. At least one block is clean. Its value is a constant plus [b|n]; because gcd(b,d)=c and c|R, the flag has period b/c=h−1 in sample indices. Every full block has at least h−1 samples, so both values occur and no full clean block is monochromatic. A run touching k+4 blocks would include k+2 consecutive full blocks, contradiction. An active but phase-incompatible split can be discarded via gcd(d,b^i); an active compatible second split cannot be treated as rare. The [34,991-term odd phase](https://github.com/Sodelin/Research-Commons/blob/cf9846103c9e7fc5cbd50c93dd6f5ef9e921c87b/research/2026-12-09-proofbridge-active-suffix-and-finite-powers/README.md#1-full-fixed-suffix-maximum-in-the-base-6-test) is an exact control against dropping c|R.

```js
function C(n,b){let s="0"+n.toString(b),t=0;for(let i=0;i+6<=s.length;i++)t+=s.startsWith("010101",i);return t;}let peak=0,n=0;for(const [b,c] of [[8,2],[9,3],[12,3]]){const d=b+c,k=2,lim=(k+3)*Math.ceil(b*b/d);for(let R=0;R<d;R+=c){let prev=[-1,-1],seq=[0,0];for(let i=0;i<2048;i++){const u=R+i*d,v=C(u*b**5+parseInt("10101",b),b);n++;for(let j=0;j<2;j++){const x=v%(j+2);seq[j]=x===prev[j]?seq[j]+1:1;prev[j]=x;peak=Math.max(peak,seq[j]);if(seq[j]>lim)throw Error();}}}}if(n!==28672||peak!==7)throw Error([n,peak]);return {n,peak};
```

## 3. Infinitely many outer widths excluding every proper-power exponent

The [earlier finitely many exponents result](https://github.com/Sodelin/Research-Commons/blob/cf9846103c9e7fc5cbd50c93dd6f5ef9e921c87b/research/2026-12-09-proofbridge-active-suffix-and-finite-powers/README.md#2-infinitely-many-width-families-excluding-any-prescribed-finite-set-of-prime-exponents) can be made simultaneous over all exponents for each sufficiently large construction. There are infinitely many h for which an explicit CRT progression of widths z makes every palindrome \(1^h0^z1^k0^z1^h\), k≥1, not a proper power. It is not a theorem for arbitrary h,z.

**Local polynomial lemma.** Let P be monic, squarefree, integral, positive degree D, and P(0)=1. Then for all sufficiently large X=2^N, P(X) is no odd proper power. Let b≥1 be its first nonconstant index. For large N, \(v_2(P(X)-1)=bN+v_2(P_b)\). If P(X)=y^q with q odd prime, y is odd and LTE gives the same valuation for y−1. Thus y≥X^b+1, and comparing with P(X)<2X^D eventually forces q≤D/b. There are finitely many such q. For each fixed q let n=floor(D/q), and take the degree-n truncation S_n of the formal qth root with constant 1; its coefficients have odd denominators by recursive division by the odd q. Then \(S_n(X)^q≡P(X)\pmod{X^{n+1}}\) in Z₂, so \(y≡S_n(X)\pmod{X^{n+1}}\) by odd-unit uniqueness (again LTE). Multiply by a fixed odd common denominator: a divisible integer of absolute size O(X^(D/q))=o(X^(n+1)) must be zero. Hence y=S_n(X), contradicting the nonzero polynomial P−S_n^q for all sufficiently large X. All steps are effective by coefficient bounds and a bound on roots of that final polynomial. The squarefree restriction matters, e.g. (1+X)^q would fail it.

**Apply the lemma.** Set p=13, d_p=12, ℓ=17, \(N_s=12·17·13^s\), \(P=Φ_{12·17·13}\), \(X=2^{13^{s-1}}\). The value P(X)=Φ_(N_s)(2). Any imprimitive prime divisor must be the largest prime dividing N_s, by the cyclotomic order criterion proved in the earlier note using Möbius inversion and LTE. That prime would be 17, but ord₁₇2=8 does not divide N_s/17. Thus every prime divisor r of P(X) has order N_s, and its exponent equals \(λ_r=v_r(2^{N_s}-1)\). The local lemma says no odd prime q divides *all* λ_r. In the prior nested-order construction choose h=(N_s/6)13^w with 2λ₁₃+s+w a power of two and z=h+N_s t. Impose the admissible projective ratio 2^12 at **every** primitive divisor r, using CRT together with the 13-adic lift. If e≡12 mod N_s then v₁₃(N) is a power of two. Otherwise each r has v_r(N)=λ_r, with no common odd prime divisor. Squares still fail mod4. The same width progression therefore excludes every proper power without requiring any individual r to be non-Wieferich. Taking larger s gives distinct, growing h.

## 4. Sixth distinct projected core excluded for graph problem #199

In the [original graph problem](https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture199.conjecture199), use the same necessary maximum-independent-set and tight-edge matching tests as [the previous projection proof](https://github.com/Sodelin/Research-Commons/blob/68a966ebd6fffdd83f7cadf09d1d506b40b7e52b/research/2026-12-09-proofbridge-suffix-and-order-obstructions/README.md#3-a-fourth-chart-exclusion-in-graph-problem-199). The new core below has 48 complete degree-color assignments up to the stated chart and 22 groups after permuting the three isolates. The exact replay finds 217 projected row multisets, all surviving the first test, zero surviving the tight-edge test. It proves this core impossible, not the full conjecture.

```js
const A=[594,389,586,148,265,448,37,42,562,261],cases=[[263],[1031,2055,4103],[1283,2307,4355],[1285,2309,4357],[1286,2310,4358],[1287,2311,4359],[3077,5125,6149],[3079,5127,6151],[3329,5377,6401],[3331,5379,6403],[3332,5380,6404],[3333,5381,6405],[3334,5382,6406],[3335,5383,6407],[7173],[7175],[7425],[7427],[7428],[7429],[7430],[7431]].map(g=>[g,g[0].toString(2).split("1").length-5]);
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
if(count.join()!=="217,217,0,0"||cases.reduce((s,[g])=>s+g.length,0)!==48)throw Error(count);return {count,witness};
```
