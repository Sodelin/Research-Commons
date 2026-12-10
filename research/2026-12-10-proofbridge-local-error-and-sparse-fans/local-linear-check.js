'use strict';
const assert = require('node:assert/strict');
const F = [[-4,2],[-3,-1],[-2,-4],[-1,3],[1,-3],[2,4],[3,1],[4,-2]];
const G = [[-4,1],[-3,-2],[-2,3],[-1,-4],[1,4],[2,-3],[3,2],[4,-1]];
const normals = t => [[1n,0n],[0n,1n],[-1n,2n],[t,1n]];
function dot([a,b],[x,y]) { return a*BigInt(x)+b*BigInt(y); }
const P = normals(2n).map(n => F.map(f => G.findIndex(g => dot(n,f) === dot(n,g))));
assert.deepEqual(P, [[0,1,2,3,4,5,6,7],[6,7,3,2,5,4,0,1],
  [2,6,7,4,3,0,1,5],[3,0,1,5,2,6,7,4]]);
for (const [j,n] of normals(2n).entries()) {
  const fs = F.map(p=>dot(n,p)), gs = G.map(p=>dot(n,p));
  assert.equal(new Set(fs).size,8);
  assert.equal(new Set(gs).size,8);
  assert(fs.every((x,i)=> x===gs[P[j][i]]));
  assert(fs.every(x=>x>=-8n && x<=8n));
  assert(P[j].every((v,i)=>P[j][7-i]===7-v));
}
for (const C of [F,G]) for (let i=0;i<8;i++)
  assert.deepEqual(C[i].map(v=>-v),C[7-i]);
const graph=Array.from({length:16},()=>[]);
for (let j=0;j<3;j++) for (let i=0;i<8;i++) {
  const k=8+P[j][i]; graph[i].push(k); graph[k].push(i);
}
const queue=[0], seen=new Set(queue);
for(let j=0;j<queue.length;j++) for(const k of graph[queue[j]]) if(!seen.has(k)) {
  seen.add(k); queue.push(k);
}
assert.equal(seen.size,16);
const q2 = t => [[-4n*t,-t,2n*t,-3n*t],[-2n*t,2n-4n*t,-2n*t-4n,2n],
  [0n,t,2n*t,-t],[4n,2n,0n,2n]];
function contracted(t) {
  const a=Array(16).fill(0n);
  for(const [j,[u,v]] of normals(t).entries()) for(let i=0;i<4;i++){
    const k=P[j][i], l=k<4?k:7-k, s=k<4?1n:-1n, q=q2(t)[j][i];
    a[i]+=q*u; a[4+i]+=q*v;
    a[8+l]-=s*q*u; a[12+l]-=s*q*v;
  }
  return a;
}
// Every coefficient polynomial has degree <=2, so exact checks at three points suffice.
for (const t of [-3n,0n,7n]) {
  const target=Array(16).fill(0n);
  for (const [i,c] of [-1n,-1n,1n,-1n].entries()) target[4+i]=2n*(t-2n)*c;
  assert.deepEqual(contracted(t),target);
}
const L=[4001n,4001n,8003n,8403n];
const qBound=[84n,82n,42n,40n]; // max |q| over the t interval, times 20
const abs = x => x<0n?-x:x;
for (let j=0;j<4;j++) {
  let actual=0n;
  for(const a of [19n,21n]) for(let i=0;i<4;i++){
    const v=abs(10n*q2(0n)[j][i]+a*(q2(1n)[j][i]-q2(0n)[j][i]));
    if(v>actual) actual=v;
  }
  assert.equal(actual,qBound[j]);
  assert(100n*qBound[j]*L[j] <= 841n*40000n);
}
assert(2n*403n<1000n);
assert(999n*19n>18820n);
assert.equal(F.reduce((s,f,i)=>s+Math.abs(f[0]-G[P[3][i]][0]),0),16);
console.log('Exact checks passed: 4 old projections and antipodal pairings; 16-node connectivity; 16 degree-2 dual coefficients; all rational constants and x-displacement sum.');
