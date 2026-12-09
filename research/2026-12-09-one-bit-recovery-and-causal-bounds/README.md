# One added bit can recover a compressed count

December 9, 2026 · Research Commons / Nolan Downard. Exact finite arithmetic check and an illustrative causal-inference transfer. No Lean verification, novelty claim, or asymptotic prime claim.

## What the extra arithmetic measurement buys

The [degree-two arithmetic ambiguity](https://github.com/Sodelin/Research-Commons/blob/fb15fa36291f47429e4d4bc395ede79b81e90493/research/2026-12-09-focused-1600-fixed-directions-and-opposite-signs/README.md) uses eleven admitted slots. Independently enumerate all 2,048 binary strings per side, fixing the five length-seven sliding sums, total, ordinal first moment and ordinal second moment. The only right string is `10100100010`; the only left strings are `10101000010` and `11000010100`. Their clean–clean counts are six and four, both realized by the underlying arithmetic windows. Thus zero extra measured bits cannot determine the count. A single test of the left composite bit at slot 2 suffices exactly (0 gives six, 1 gives four); left slots 3,5,7,9,10 would also suffice.

## Finite check on different arithmetic blocks

At X=900,000, 1,200,000 and 1,800,000, screen phase 0 mod 30 in [X/2,X] by all primes through floor(cuberoot(X+1)), and partition the admitted centers in order into disjoint 11-slot groups, dropping any partial final group. Use the same window length and moment measurements as above. For each group enumerate every compatible pair of binary strings. Choose a query without seeing the answer: either always read left slot 1, read the first bit that varies among feasible strings, or minimize the worst residual range of the clean–clean count. Ties use the lowest slot index, all left positions before right. Trial division supplies the actual bits only for producing/verifying measured summaries and evaluating the chosen single query.

| X | Full groups | Ambiguous before query | Resolved by fixed slot 1 | Resolved by first varying bit | Resolved by one-step minimax |
|---:|---:|---:|---:|---:|---:|
| 900,000 | 268 | 9 | 0 | 9 | 9 |
| 1,200,000 | 338 | 13 | 0 | 13 | 13 |
| 1,800,000 | 477 | 22 | 0 | 21 | 21 |
| Total | 1,083 | 44 | 0 | 43 | 43 |

The mean residual range width among initially ambiguous groups was 55/44 for fixed slot 1 and 3/44 with either adaptive selector. The simple first-varying rule matched minimax on these realized inputs; this does not imply they agree generally. The blocks are different from the motivating examples, but this is an exploratory deterministic check, not a prespecified inferential study, a probabilistic generalization, or a lower bound for infinitely many twins.

## Cross-field application: audit what a trial's data actually identify

Use a hypothetical parallel-groups randomized training study with binary success, not any actual study data. If population success probabilities are p₀ under solo training and p₁ under guided training, the benefit fraction P(Y₁=1,Y₀=0) is bounded sharply by max(0,p₁−p₀) and min(p₁,1−p₀). To see it, put q=P(Y₁=Y₀=1); the four table entries are q,p₁−q,p₀−q,1−p₀−p₁+q, so nonnegativity gives the exact interval for q. For p₀=.40,p₁=.60, the average difference is +20 percentage points but 20% to 60% could benefit, even with perfectly known marginal rates. One endpoint has 20% helped and none harmed; the other has 60% helped and 40% harmed.

Two equally sized pretreatment strata with (p₀,p₁)=(.80,1) and (0,.20) pool to the same rates but pin the overall benefit fraction to 20%. In practice report sampling uncertainty as well as identification bounds; don't interpret sample arm proportions as exact population marginals. One cannot obtain the missing paired potential outcomes by looking up one extra bit in a standard parallel-groups design. Unlike the arithmetic example they are not both jointly observed, and repeat training generally is not a repeat of the same untreated baseline. The transfer is an exact criterion for what the measurements establish and what extra design information can sharpen the answer, not an original causal-identification theorem. See [Lu, Ding and Dasgupta](https://arxiv.org/html/1507.01542#S3.SS2).

## Reproduction

Run in a modern JavaScript shell by wrapping as a function and printing the returned value:

```js
const n=11,L=7,mask=(1<<n)-1;
const pop=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
const key=x=>{let w=Array.from({length:n-L+1},(_,j)=>pop(x>>j&127));let m1=0,m2=0;for(let i=0;i<n;i++)if(x>>i&1){m1+=i+1;m2+=(i+1)**2}return w.join(",")+"|"+m1+"|"+m2};
const B=new Map();for(let x=0;x<=mask;x++){const k=key(x);if(!B.has(k))B.set(k,[]);B.get(k).push(x);}
const width=c=>{let v=c.map(([a,b])=>pop(mask&~(a|b)));return Math.max(...v)-Math.min(...v)};
const bit=(a,b,q)=>((q<n?a>>q:b>>(q-n))&1);
const split=(c,q)=>[c.filter(([a,b])=>!bit(a,b,q)),c.filter(([a,b])=>bit(a,b,q))];
const out={};for(const X of [900000,1200000,1800000]){const y=Math.floor(Math.cbrt(X+1)),p=[];for(let d=2;d<=y;d++)if(p.every(q=>d%q))p.push(d);const C=[];const prime=k=>{for(let d=2;d*d<=k;d++)if(k%d===0)return false;return true};
for(let m=Math.ceil(X/60)*30;m<=X;m+=30)if(p.every(d=>(m-1)%d&&(m+1)%d))C.push([!prime(m-1),!prime(m+1)]);
let groups=0,amb=0;let totals=Array.from({length:3},()=>({resolved:0,residualWidth:0}));
for(let j=0;j+n<=C.length;j+=n){groups++;let a=0,b=0;C.slice(j,j+n).forEach(([l,r],i)=>{a|=l<<i;b|=r<<i;});const c=B.get(key(a)).flatMap(l=>B.get(key(b)).map(r=>[l,r]));if(!width(c))continue;amb++;
let choices=Array.from({length:2*n},(_,q)=>({q,bins:split(c,q)}));const first=choices.find(x=>x.bins.every(y=>y.length));const minimax=[...choices].sort((x,y)=>Math.max(...x.bins.filter(y=>y.length).map(width))-Math.max(...y.bins.filter(y=>y.length).map(width))||x.q-y.q)[0];
[choices[0],first,minimax].forEach((x,i)=>{let w=width(x.bins[bit(a,b,x.q)]);totals[i].resolved+=!w;totals[i].residualWidth+=w;});}out[X]={admitted:C.length,groups,amb,alwaysFirst:totals[0],firstVarying:totals[1],minimax:totals[2]};}
return out;
```
