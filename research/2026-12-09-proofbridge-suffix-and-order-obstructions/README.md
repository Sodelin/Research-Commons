# ProofBridge continuation: a suffix obstruction, a second prime-order pair, and a graph exclusion

December 9, 2026. Scoped hand arguments and exact replays, developed and checked with substantive AI assistance in ChatGPT under the Research Commons steward’s direction. No priority or Lean claim. The companion [arbitrary fixed-radix prime proof](https://github.com/Sodelin/Research-Commons/blob/c2f312cd375f0c4c13480ff41e50648bd5c5e98c/research/2026-12-09-chang-verwee-all-radix-prime-laws/README.md) is published separately.

## 1. An active suffix destroys the only double-collapse phase

Consider Sobolewski-padded overlapping counts of pattern 010101 in base 6, stride 8, with the fixed last five digits 10101 appended to every input. This means the actual lifted stride is \(8·6^5\), and the original variable n indexes the high prefix. For the phase n≡4 mod8, the lifted count is exactly
```
C(floor(n/36)) + [n≡0 mod 6],
```
where C counts the same pattern without the appended five digits. Thus this phase has exact maximum monochromatic length 3 for modulus 2 and 2 for every modulus ≥3. This says nothing about the maximal phase overall or arbitrary suffixes. Compare the [inactive suffix theorem](https://github.com/Sodelin/Research-Commons/blob/f498388fdaf37cc816176abc1d445b046ed60d79/research/2026-12-09-proofbridge-digits-orders-graphs/README.md#1-gapped-markers-with-three-nonzero-digits).

The three possible crossings use 1, 3, or 5 digits in the high prefix and require n≡0 mod6, n≡6 mod6³, and n≡222 mod6⁵, respectively. The last two are impossible on this phase, both requiring 6 mod8. There is no wholly internal suffix hit. Here h=4, W=6⁶, s=1333. The double-collapse residue formula gives choices 4 and 5 mod8; the latter is rejected since s≡5 mod8. In the phase 4, neither the last digit nor the next low digit produces a direct spike, so \(C(n)=C(\lfloor n/36\rfloor)\). For a fixed quotient the extra indicators in sample order are [0,1,0,0] for an even quotient, [1,0,0,1,0] for an odd quotient. A run cannot span three quotients because it would have to contain an entire nonconstant block. Within or across neighboring blocks no more than three terms are possible; only the even-to-odd boundary has a possible three-term join. On that boundary C(t)−C(t−1) is 0 or 1: if t is odd then incrementing t−1 has no radix-6 carry, and only the occurrence ending at the unit can change, from absent to possibly present. The inter-block color change is thus 1 or 2, so a three-term run can survive only modulo 2. Literal witnesses and controls below verify the two maxima.

```js
const base=6,W=base**6,s=parseInt("010101",6),pow=base**5,u=parseInt("10101",6);function cc(x){let r="0"+x.toString(6),n=0;for(let i=0;i+6<=r.length;i++)if(r.startsWith("010101",i))n++;return n;}let count=0;for(let n=4;n<72004;n+=8){if(n%216===6||n%7776===222||cc(n)!==cc(Math.floor(n/36))||cc(pow*n+u)!==cc(Math.floor(n/36))+ +(n%6===0))throw Error([n,cc(n)]);count++;}const v=[47972,47980,47988].map(n=>cc(pow*n+u)),w=[20,28].map(n=>cc(pow*n+u));if(v.join()!=="0,0,2"||w[0]!==w[1])throw Error();return {count,W,s,v,w};
```

## 2. A second infinite width family from nested prime orders

Apply the [nested-order theorem](https://github.com/Sodelin/Research-Commons/blob/f498388fdaf37cc816176abc1d445b046ed60d79/research/2026-12-09-proofbridge-digits-orders-graphs/README.md#2-a-reproducible-family-of-higher-order-prime-conflicts) to p=241 and r=46,273. The orders of 2 are 24 and \(5784=24·241\); both intrinsic valuations are 1 (in particular \(2^{5784}\bmod r²=1,798,353,873\)). Taking h=232,324 gives normalized ratio condition \(t≡22847\pmod r\), and requiring \(241³|t\) lets CRT select \(t≡473998053623\pmod{241³r}\). Consequently every positive central width k is ruled out as a proper power whenever \(z≡2741604742387756\pmod{3746338960923672}\). The obstructing valuations are respectively 1 at r or 4 at p, and the binary tail excludes squares.

Even for a primitive r whose intrinsic valuation λ is not a power of two, the construction still excludes every odd prime exponent not dividing λ. The p-side valuation is a power of two regardless; the r-side valuation is λ. This gives an exact limitation, not an unproved guarantee of infinitely many qualifying pairs.

```js
const p=241n,r=46273n,dp=24n,dr=5784n,h=232324n,t=473998053623n,z=h+dr*t;function P(e,M){let x=2n,u=1n;for(;e;e>>=1n,x=x*x%M)if(e&1n)u=u*x%M;return u;}for(let i=2n;i*i<=r;i++)if(r%i===0n)throw Error("composite");if(P(dr,r)!==1n||[2n,3n,241n].some(d=>P(dr/d,r)===1n)||P(dr,r*r)!==1798353873n||P(dp,p*p)===1n||t%p**3n||t%r!==22847n)throw Error("order or class");
const rr=r*r,A=P(h,rr),R=P(z,rr),U=(1n+(A-1n)*R)%rr,D=(A*R-A+1n)%rr;if(U%r||D%r||((U*P(dp,r)-D)%rr)!==0n)throw Error("wrong ratio");return {z:String(z),period:String(dr*p**3n*r),rLift:String(P(dr,rr))};
```

## 3. A fourth chart exclusion in graph problem #199

For [Written on the Wall II #199](https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture199.conjecture199), use the same necessary maximum-I and tight-edge conditions as the [previous finite core](https://github.com/Sodelin/Research-Commons/blob/f498388fdaf37cc816176abc1d445b046ed60d79/research/2026-12-09-proofbridge-digits-orders-graphs/README.md#3-a-third-finite-core-excluded-in-graph-problem-199), with the different active adjacency masks below. The remaining 44 degree assignments on this core reduce to 20 classes upon permuting three isolates. Their exact projected multisets number 615 and all pass the maximum-I Hall test, but none passes tight-edge Hall. The enumeration is sufficient for this core because the latter test is necessary independent of isolate completions; there is no attempt to infer global sufficiency.

```js
const A=[210,261,586,404,521,448,37,41,554,276],cases=[[269],[1037,2061,4109],[1285,2309,4357],[1289,2313,4361],[1292,2316,4364],[1293,2317,4365],[3077,5125,6149],[3085,5133,6157],[3329,5377,6401],[3333,5381,6405],[3337,5385,6409],[3340,5388,6412],[3341,5389,6413],[7173],[7181],[7425],[7429],[7433],[7436],[7437]].map(g=>[g,g[0].toString(2).split("1").length-5]);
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
if(count.join()!=="615,615,0,0"||cases.reduce((s,[g])=>s+g.length,0)!==44)throw Error(count);return {count,witness};
```
