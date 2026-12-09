# ProofBridge continuation: three-marker carries, nested prime orders, and an induced-tree exclusion

December 9, 2026. Scoped research results, with hand arguments and exact replays developed and independently checked in ChatGPT under the Research Commons steward’s direction. No Lean or priority claim; none is a blanket solution of the associated open problem. The companion calculation on primes is published separately as the [fixed-block Problem 3 proof](https://github.com/Sodelin/Research-Commons/blob/26d384c1cd099277c0fa56e69ea057ac0f852653/research/2026-12-09-chang-verwee-problem3/README.md) and [wider integer theorem](https://github.com/Sodelin/Research-Commons/blob/463408de6ac33635dfedb03c6be8a661badea28a/research/2026-12-09-chang-verwee-problem3-radix-transport/README.md).

## 1. Gapped markers with three nonzero digits

For overlapping counts of \(v=0^ℓa0^r z0^t w\) in base b, take \(ℓ,r,t≥1\), nonzero a,z,w, modulus m≥2, \(b=c(h-1)≥6,c≥2,h≥3,d=ch\). Put W=b^|v| and s=[v]_b. Use ℓ virtual leading zeros for the padded convention. This is a scoped extension of the two-marker results, in the direction of [Sobolewski's pattern-count questions](https://arxiv.org/html/2204.05287v2#S6). Here the stride is unlifted, or a lift whose suffix contributes no varying flags on the phase considered.

If \(h∤W\), the exact padded maximum is \(2W-2-2⌊(W-1)/h⌋+\epsilon\), where \(\epsilon=1\) exactly if a=z=w=1, r=t>ℓ, W≡1 mod h and m=2. If \(h|W\), the double-collapse formula for the unlifted stride uses the same substitution of s and W: take \(R=c((-s-1)\bmod h)+e\), \(0≤e<c\), excluding \(R\equiv s\pmod{\gcd(d,W)}\). Then maximize \(1+\lfloor(N-1-((R-U)\bmod d))/d\rfloor\), with \((N,U)=(b²(W-1),b²(s+1))\) padded, \((b²(W+s),0)\) canonical. No claim for varying active-suffix flags.

**Why.** For block pW+x the low-site occurrence is x=s. Every occurrence crossing the block boundary gives an interval \([u_i b^i,(u_i+1)b^i)\) if the high part ends with prefix_i of the motif (u_i is the numeric suffix after the first i motif digits). The i≤ℓ geometric intervals are above s; all other possible endpoints are multiples of b². Hence a retained x=s−1 or outgoing x=s+1 or s+2 forces a cut, and an incoming skip over s−1 can fail only if w=1. Comparing the digit words on the two sides of the crossing forces i=r+1 and r=t≥ℓ: the lower endpoint can add one extra to the spike only when a=z=w=1, and the upper endpoint can cancel the spike only when a=z=2,w=1.

The upper-end cancellation cannot extend a whole run: the relevant early band runs from \(2b^{2r+2}+b^{r+1}\) to \(2b^{2r+2}+2b^{r+1}\); the other possible nongeometric band ends by \(2b^{2r+2}\), leaving at least b² before this band. Hence both baseline and changed count are sampled earlier in the terminal high. In the lower-end case r=t=ℓ, the middle high immediately before the terminal high ends in at least ℓ+1 zeroes, producing a different visible geometric pulse. If r=t>ℓ, choose terminal high \((b^{ℓ+1}+1)b^{r-ℓ}\); its two ones have gap ℓ rather than r, so there is no extra crossing band. The prior highs end b−2 and b−1 with no intervening pulse. The terminal spike adds exactly two when its predecessor is skipped, invisible modulo two and only then. Skipping that predecessor at the end of the long two-high gap is equivalent to W≡1 mod h. In all cases the outgoing cut holds. Writing n=ck+e and taking the prefix floor(n/b) skips one residue mod h; for h∤W consecutive spikes cannot both be omitted, so the longest open gap is the two-block gap stated. Direct n-spikes force the next change because w+d<b². For h|W the two erased positions are n and floor(n/b); then the remaining quotient visits every consecutive position, and its W−1 plateau and W+s initial opening give the formula. Other phases have an earlier direct or prefix cut.

**Exact control.** For b=8,d=10 and v=01001001, the constructive parity run has 26,843,545 samples; its terminal count is 2 and the next count is 1. The interval proof, not the 26 sampled checks, covers the entire run.

```js
const b=8,c=2,h=5,d=10,W=b**8,s=parseInt("01001001",b),Q=520,n=69526884376,m=26843545,pat="01001001";const cnt=x=>{const q="0"+x.toString(b);let z=0;for(let i=0;i+8<=q.length;i++)if(q.startsWith(pat,i))z++;return z;};
if(W!==16777216||s!==262657||n%d!==6||Math.floor(n/b)!==(Q-2)*W+s+2||Math.floor((n+(m-1)*d)/b)!==Q*W+s||m!==2*W-1-2*Math.floor((W-1)/h))throw Error("endpoints");
const rows=[];for(const i of [0,1,2,3,4,5,6,7,8,9,10,11,12,...Array.from({length:13},(_,i)=>m-12+i)]){const f=n+i*d,q=Math.floor(f/b),z=cnt(f);if(z!==cnt(q)||z!==(i===m-1?2:i===m?1:0))throw Error("control "+[i,q,z]);rows.push([i,q%W,z]);}return rows.slice(-5);
```

## 2. A reproducible family of higher-order prime conflicts

For the palindrome \(1^h0^z1^k0^z1^h\), let A=2^h, R=2^z, C=A²−A+1, U=1+(A−1)R, D=AR−A+1, and e=h+z+k. Its value is \(N=2^eU-D\). Suppose distinct primes p,r>3 have orders \(d_p=\operatorname{ord}_p2\) divisible by 6 and \(d_r=d_p p^s u\), s≥1, gcd(u,6p)=1. Put \(λ_i=v_i(2^{d_i}-1)\), and suppose λ_r is a power of two. Then there is an explicit h and an infinite progression of z for which N is never a proper power, for every positive k.

Pick w≥0 so 2λ_p+s+w is a power of two, and put h=(d_r/6)p^w. Then A has order six at both primes. Because p,r>3, LTE on \(A^6-1\) gives v_p(C)=λ_p+s+w and v_r(C)=λ_r (the other cyclotomic factors are units). Write z=h+d_r t and require \(p^{λ_p+w+1}|t\). Then \(v_p(R-A)≥2λ_p+s+w+1\), and the ratio of D and U after cancelling their common p-adic valuation is 1 mod \(p^{λ_p+1}\). At r the analogous normalized quotient is fractional linear in t mod r, with nonzero determinant and the sole missing projective value A/(A−1)=A^−1. Choose its value 2^{d_p}: this is allowed because d_p divides d_r but does not divide h. This gives a single unit target class for t mod r, combinable by CRT with the p restriction. Now either e is not d_p mod d_r and v_r(N)=λ_r, or it is and \(v_p(2^e-1)=λ_p\), so \(v_p(N)=2λ_p+s+w\). Both possible obstructing valuations are powers of two, excluding every odd prime exponent. The constructed widths are ≥2 and N≡3 mod4, excluding squares.

For p=13,r=313, the construction gives h=338 and z≡42,499,106 mod 107,275,116. The [earlier explicit witness](https://github.com/Sodelin/Research-Commons/blob/ff954bb46e7ef5cf7c55f24b84c4afd00d25a8d8/research/2026-12-09-proofbridge-extension-notes/README.md#3-palindromes-higher-order-cross-prime-obstruction) checks the two valuations. The primitive-divisor theorem supplies order nesting at these exponents but does **not** guarantee the required intrinsic valuation λ_r; no assertion of infinitely many qualifying prime pairs follows.

## 3. A third finite core excluded in graph problem #199

[Written on the Wall II, Graph Conjecture 199](https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture199.conjecture199). Within the tracked triangle-free order-21 case with independent set I of size 8, this is a further finite reduction only. Take the 10 active B-vertex adjacency masks below and three B-isolates. The listed 52 rows of the degree chart are represented by 24 parameter groups under permutation of those isolates. The mask w marks high-degree B vertices (6 or 7), and h counts the high I rows. Each I row is an independent active-B mask of size 3 or 4: at most three B-isolates can fill its remaining degree, and a larger active independent subset is absent in this core. Accordingly require the column demands C_i=6+[i∈w]−d_B(i) and at least h size-4 rows.

For an independent S within active B, at least |S| I rows must meet S: otherwise substituting S for those neighbors gives a larger independent set. For each tight edge ab with C_a+C_b=6, every subset T⊆N_B(a)\{b\} must meet at least |T| old I rows containing b. Indeed the tree cap of 8 requires that the off-edge double star has a cross matching of size at least d(a)+d(b)−8. At equality of column sums this is the number of B slots in those neighborhoods. Each matching edge uses at least one B slot, since I is independent, so every such slot must match a distinct I vertex. This is a necessary filter, not a general sufficiency claim.

The independent exact replay has 1,110 projected row multisets, 1,082 after maximum-I Hall, and zero after tight-edge Hall. No isolate completion or extra full-matching assumption is used. The global graph problem is not resolved.

```js
const A=[338,645,330,148,521,448,37,42,549,274],cases=[[[263],0],[[1031,2055,4103],0],[[1283,2307,4355],0],[[1285,2309,4357],0],[[1286,2310,4358],0],[[1287,2311,4359],1],[[3075,5123,6147],0],[[3078,5126,6150],0],[[3079,5127,6151],1],[[3329,5377,6401],0],[[3331,5379,6403],1],[[3332,5380,6404],0],[[3333,5381,6405],1],[[3334,5382,6406],1],[[3335,5383,6407],2],[[7171],1],[[7174],1],[[7175],2],[[7425],1],[[7427],2],[[7428],1],[[7429],2],[[7430],2],[[7431],3]];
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
if(count.join()!=="1110,1082,0,0"||cases.reduce((s,[g])=>s+g.length,0)!==52)throw Error(count);return {count,witness};
```
