# Exact disagreement tables for substitutions

Nolan Downard / Research Commons, December 9, 2026. Hand reduction plus finite exact closure tables. This audit answers the practical question in the [prime-position elimination note](../2026-12-09-pisot-prime-position-exact-elimination/README.md): can we find or count differences without writing out both words? The proof does not invoke the general Pisot substitution conjecture.

## Replace a long comparison by a short table

Take two words using the same number of each letter. Read both from their common start and cut as soon as their running letter-count vectors agree, repeating until the end. Each piece has two rows of equal length and equal letter counts, and no earlier proper cut; it is an irreducible balanced pair. Substituting both rows preserves equality of their new lengths, so applying the same cut procedure separately inside each old piece gives the legal cuts of the concatenation. Identical single-letter pieces can be ignored for counting, and recorded with their current length for locating indices. This is the classical balanced-pair operation used in [Barge–Štimac–Williams](https://doi.org/10.3934/dcds.2013.33.579); here it is applied to exact Hamming comparisons at indexed positions, not used as an automatic spectral assertion.

If the nonidentical pair states reached from the initial pair form a finite closed table, let \(M_{ij}\) count the new pieces of type \(j\) from inflating a piece of type \(i\). We can ignore orientation for counting and locating the mismatch set (retain it if the two actual output labels are needed). With \(D_i(0)\) the literal Hamming distance of the short rows,
\[
D(k)=M^kD(0).
\]
Thus an exact count at depth \(k\) requires only powering a fixed matrix, not expanding the words. This statement counts arithmetic operations, not bit complexity. For locations, retain the **ordered** pieces and lengths in each replacement row, and precompute the lengths and counts at every remaining depth. Descend only into pieces with nonzero mismatch count, advancing the position by the computed length of each skipped piece. For a machine of fixed finite size and a single initial pair, locating all \(D\) mismatches takes \(O(k+kD)\) visited tree records, ignoring the cost of big-integer arithmetic: each explored nonzero subtree can be charged to a leaf mismatch, at most once per level. The count at a single index or the rank of a mismatch can likewise be computed via the ordered children without materializing the output. The prime set in the query is separate; filter the candidate positions (or short start windows for factors) only afterward.

## Four-state Tribonacci example

Use \(a\mapsto ab,b\mapsto ac,c\mapsto a\), starting from \(ab\mid ba\). Each row below lists only nonidentical children; identical children are irrelevant to the count.

| Pair | Literal mismatches | Nonidentical children after one inflation |
|---|---:|---|
| \(ab\mid ba\) | 2 | \(bac\mid cab\) |
| \(bac\mid cab\) | 2 | \(abac\mid caba\) |
| \(abac\mid caba\) | 4 | two \(ab\mid ba\), one \(ac\mid ca\) |
| \(ac\mid ca\) | 2 | \(ab\mid ba\) |

Thus the exact mismatch count \(d_k\) satisfies \(d_{k+4}=2d_{k+1}+d_k\) with initial \(2,2,4,6\). It gives 1,462 mismatches at depth 20, 41,472 at 30 and 914,392,766 at 60. The first two also match the independent block-stack comparator. The table gives disagreement **counts** exactly, not prime-disagreement counts without the final location query.

The same replay gives a one-state constant mismatch count 2 for the Fibonacci and \(a\mapsto aab,b\mapsto a\) unit examples; for Tetranacci \(a\mapsto ab,b\mapsto ac,c\mapsto ad,d\mapsto a\) there are ten states (including 2,684,402 mismatches at depth 30); and for the nonunit P2 example \(a\mapsto aab,b\mapsto aa\) there are two states with mismatch count \(2^k\) for \(k\ge1\). For the separate reducible \(4,-2\) candidate, use \(a\mapsto aab,b\mapsto a^8\). The bounded test did **not** close: consecutive irreducible state lengths included \(2,9,30,128,492,2004,7940,31908,127332\). This explains why copying the four-state trick is not presently justified there; a bounded failure does not prove infinitude or preclude a different machine.

## Replay

```js
function balancedMachine(rules,left,right,cap=1000){
const states=[],idx=new Map,edges=[],alphabet=Object.keys(rules);
function intern(A,B){if(A===B)return -1; const pair=A<B?[A,B]:[B,A],key=pair.join("|");if(!idx.has(key)){idx.set(key,states.length);states.push(pair)}return idx.get(key)}
function image(s){return [...s].map(x=>rules[x]).join("")}
function chunks(A,B){if(A.length!==B.length)throw Error("not balanced length");const d=Object.fromEntries(alphabet.map(x=>[x,0])), res=[];let i=0;for(let j=0;j<A.length;j++){d[A[j]]++;d[B[j]]--;if(alphabet.every(x=>d[x]===0)){res.push([A.slice(i,j+1),B.slice(i,j+1)]);i=j+1}}if(i!==A.length)throw Error("not balanced composition");return res;}
const root=chunks(left,right).map(([a,b])=>intern(a,b)).filter(x=>x>=0);
for(let i=0;i<states.length;i++){if(states.length>cap)return {complete:false,count:states.length};const [a,b]=states[i];if(a.length>50000)return {complete:false,count:states.length,largest:a.length};const row={};for(const [A,B] of chunks(image(a),image(b))){const t=intern(A,B);if(t>=0)row[t]=(row[t]||0)+1;}edges.push(row)}
let at=states.map(([a,b])=>[...a].reduce((s,c,i)=>s+BigInt(c!==b[i]),0n)),counts=[];
for(let k=0;k<=60;k++){counts.push(String(root.reduce((s,i)=>s+at[i],0n)));at=edges.map(row=>Object.entries(row).reduce((s,[i,n])=>s+BigInt(n)*at[i],0n));}
return {complete:true,states,edges,root,counts};
}
```
