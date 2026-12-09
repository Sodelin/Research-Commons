# ProofBridge follow-through: active seams, a square obstruction, and a pivoted graph check

December 9, 2026. Exact hand results and finite replays developed and independently checked in ChatGPT under the Research Commons steward’s direction. No priority or external acceptance claim. The companion [repunit prime theorem](https://github.com/Sodelin/Research-Commons/blob/e50b4dab8a2c476034bf6ab01cac1396a1ac7241/research/2026-12-09-repunit-prime-terminal-endings/README.md) and [source-only Lean lemma](https://github.com/Sodelin/Research-Commons/blob/e0e20bf23604981fca9069870b746e4b5b28645c/research/2026-12-09-chang-verwee-cubic-six-way/RelativeUnitGuard.lean) are separate. The [second six-way round](https://github.com/Sodelin/Research-Commons/blob/7da592c29e8b43eaeecbb8b9dc868c03721b83a2/research/2026-12-09-chang-verwee-cubic-six-way/README.md) shows how the approaches performed.

## 1. A cleaner suffix guard when both first and second seams are active

Retain padded counts of a motif beginning in zero and ending in a nonzero digit, b=c(h−1)≥6, d=ch, c≥2,h≥3, a fixed radix suffix, and a sampled phase R mod d with c|R and no direct n-spike. If both the first and second suffix splits are active, the monochromatic maximum on that phase is at most \(3\lceil b²/d\rceil\), for every count modulus at least 2. This extends the [guard with split 2 absent](https://github.com/Sodelin/Research-Commons/blob/cb8e931bf6feab4cccd61ce3cf821e8f53e37718/research/2026-12-09-proofbridge-primitive-orders-and-guards/README.md#2-portable-active-suffix-guard-for-p10).

The coexistence of splits 1 and 2 says that the motif's suffix after two positions is the prefix of its suffix after one. Hence the motif is 0a^r with a nonzero. Every active seam after the first then requires a last prefix digit a, so is disjoint from the first flag [b|n]. On a full t-block, t=floor(n/b²), the sampling covers every digit compatible modulo c: a complete period of length h−1 fits. If h≥4 there is a compatible digit other than 0 and a, so there is both an F1 hit and a point with no seam flag. For h=3, if a is compatible it must be c, and longer flags occur only at two possible offsets mod b², namely c (split 2) and 2c²+c (all longer splits). When c≥5 there are at least three F1 nonhits and so one survives. When c=4 the two offsets cannot occur together modulo d, and there are at least two nonhits. When c=3 both offsets require R=3 mod9, the direct-spike phase for the motif 0·3^r, excluded by hypothesis. If a was incompatible, every longer flag was absent from the start. Thus in any full block without a q-spike (q=floor(n/b)), the total count cannot be monochromatic: its constant part plus seam count takes consecutive values. Since any two full t-blocks include one without the q-spike, a run can touch at most three blocks. A separate literal seam-only check covered 246,942 phase blocks; it does not replace the analytic block argument.

## 2. A square-free strip for the binary palindrome with h=1

For the palindrome 1·0^z·1^k·0^z·1, with z≥3 and even k≥2, there is no square when k≤3z−6. This covers every fixed even offset k−2z for sufficiently large z and does not settle k>3z−6.

Put \(X=2^{z+1}=4M\) and \(N=2^{k-1}X²+(2^k-1)X+1\). A square root y would be odd and \(v_2(y²−1)=z+1\), so \(y=2Mt+ε\), \(ε=±1,t>0\). Expanding and reducing the quotient of N−1 by 4M gives \(εt≡2^k-1\pmod M\), while
\[
\frac{y}{2M}=\sqrt{2^{k+1}+(2^k-1)/M+1/(4M²)}.
\]
If k≤z−2, the two positive candidate residue representatives are at least 2^k−1, whereas the root bound gives 1≤t<2^k−1 (M≥2^(k+1), also for k=2). For z−1≤k≤2z−4, t≡±1 and the same bound gives 1<t<M−1 for M≥8, since 2^k≤M²/4. The exceptional z=3,k=2 is N=561 strictly between consecutive squares 23² and 24². There is no remaining even integer k between that range and 2z−2.

For k≥2z−2 take \(a²=2^{k-2z+3}\), so a≥√2 with integer nonsquare a². Comparing the displayed radicand after dividing by M² gives
\[
|t/M-a|≤a/(4M)+1/(2M²).
\]
Yet \(t≡±1\pmod M\) gives distance at most 1/M from an integer, hence \(\|a\|≤(1+a/4+1/(2M))/M\). The nearest integer n to a instead gives \(\|a\|≥1/(a+n)>1/(2.5a)\) by factoring the nonzero integer a²−n². These are incompatible for M≥4a², exactly k≤3z−6. This is a binary-layer exclusion, distinct from the nested-order constructions. The code replays exact square-root checks on 5,852 sample cases.

```js
function isqrt(n){let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}let checked=0;for(let z=3;z<=90;z++)for(let k=2;k<=3*z-6;k+=2){const X=2n**BigInt(z+1),N=2n**BigInt(k-1)*X*X+(2n**BigInt(k)-1n)*X+1n,r=isqrt(N);if(r*r===N)throw Error([z,k]);checked++;}return checked;
```

## 3. Graph #199: a pivoted seventh residual core

Under the fixed [#199 projection/matching conditions](https://github.com/Sodelin/Research-Commons/blob/cb8e931bf6feab4cccd61ce3cf821e8f53e37718/research/2026-12-09-proofbridge-primitive-orders-and-guards/README.md#4-sixth-distinct-projected-core-excluded-for-graph-problem-199), the distinct core below has 44 complete degree colors in 20 isolate-permutation groups. The exact replay gives 3,756 projected multisets, 3,257 passing max-I Hall, zero passing tight Hall. Pivot on the deficient column with fewest currently feasible masks; exhaust that column in sorted mask order, then choose the next pivot. This is still exact: for any completed multiset, all its remaining masks through the pivot must be chosen first in their unique sorted order. The change avoids a broad enumeration that failed to finish. This core has a **size-five** independent projected mask; the previous size-four pruning bound cannot be reused. In fact, using the old size-four bound returns a false raw count of 1,790, so this is a real regression control even though both runs end at zero tight-Hall survivors.

```js
const A=[562,197,522,212,265,449,42,42,560,261],cases=[[43],[1035,2059,4107],[1059,2083,4131],[1065,2089,4137],[1066,2090,4138],[1067,2091,4139],[3082,5130,6154],[3083,5131,6155],[3107,5155,6179],[3112,5160,6184],[3113,5161,6185],[3114,5162,6186],[3115,5163,6187],[7178],[7179],[7203],[7208],[7209],[7210],[7211]].map(g=>[g,g[0].toString(2).split("1").length-5]);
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
function dfs(p,j,l,h4){const sum=D.reduce((v,c)=>v+c,0);if(sum<3*l||sum>5*l||D.some(c=>c<0||c>l)||h4+l<h)return;if(!l){test();return;}
let mask=0;for(let k=0;k<10;k++)if(D[k]>0)mask|=1<<k;const F=M.map((s,i)=>[s,i]).filter(([s])=>(s&mask)===s);
if(p<0||D[p]===0){j=0;let best=Infinity;for(let k=0;k<10;k++)if(D[k]>0){const n=F.filter(([s])=>s>>k&1).length;if(n<best){p=k;best=n;}}}
for(const [s,i] of F){if(i<j||!(s>>p&1))continue;for(let k=0;k<10;k++)if(s>>k&1)D[k]--;R.push(s);dfs(p,i,l-1,h4+(pop(s)>=4));R.pop();for(let k=0;k<10;k++)if(s>>k&1)D[k]++;}}
dfs(-1,0,8,0);}
if(count.join()!=="3756,3257,0,0"||cases.reduce((s,[g])=>s+g.length,0)!==44)throw Error(count);return {count,witness};
```
