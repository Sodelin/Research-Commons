// Exact arithmetic certificate for the dyadic second moment. Run: node check-second-moment.cjs
'use strict';
const assert = require('node:assert/strict');
const M = [[["1","0","0","0","0","0","0","0","0","0"],["0","1","0","0","0","0","0","0","0","0"],["1","-1","0","0","0","0","0","0","0","0"],["0","0","0","0","0","0","0","0","0","0"],["0","0","0","0","0","1","0","0","0","0"],["3","-2","-2","2","0","0","0","0","0","0"],["0","1","0","0","0","0","0","2","0","0"],["0","1","0","0","0","0","0","0","0","0"],["7","-7","-2","2","0","0","0","0","0","0"],["0","2","0","-3","0","0","0","5","0","0"]],[["1","0","0","0","0","0","0","0","0","0"],["1","-1","0","0","0","0","0","0","0","0"],["0","0","1","0","0","0","0","0","0","0"],["0","0","1","-1","0","0","0","0","0","0"],["0","0","0","0","0","0","1","0","0","0"],["0","0","0","0","0","0","0","0","1","0"],["0","0","0","0","0","0","0","0","0","1"],["0","0","3","-12","0","-2","0","2","1","0"],["0","1","3","15","0","4","0","-4","0","0"],["0","0","0","0","0","0","-2","0","0","3"]]].map(a=>a.map(row=>row.map(BigInt)));
const v = ["1","0","1","0","1","1","0","0","5","0"].map(BigInt);
const pairs = Array.from({length:100},(_,i)=>[Math.floor(i/10),i%10]);
const A = pairs.map(([i,j])=>pairs.map(([u,w])=>M[0][i][u]*M[0][j][w]+M[1][i][u]*M[1][j][w]).flatMap((c,i)=>c===0n?[]:[[i,c]]));
let x = pairs.map(([i,j])=>v[i]*v[j]);
const a = [];
for(let k=0;k<=108;k++){
  a.push(x[44]);
  x=A.map(row=>row.reduce((s,[i,c])=>s+c*x[i],0n));
}
const q=[1n,-9n,27n,-27n,-12n,36n,-16n];
const res=k=>q.slice(0,k+1).reduce((s,c,i)=>s+c*a[k-i],0n);
assert.deepEqual(a.slice(0,9),[1n,1n,26n,245n,1322n,6181n,26746n,111621n,456738n]);
assert.deepEqual(a.slice(0,9).map((_,k)=>res(k)),[1n,-8n,44n,11n,-220n,220n,-96n,80n,-56n]);
// A 100-dimensional orbit satisfies its characteristic recurrence; these
// are the first 100 residuals starting at k=9. All later residuals vanish.
for(let k=9;k<=108;k++) assert.equal(res(k),0n,'residual '+k);
console.log('PASS: exact numerator and 100 consecutive zero residuals');
