'use strict';
const assert=require('node:assert/strict');
const patterns=require('./weighted-cap-data.json');
const ids=b=>[0,1,2,3,4].filter(i=>(b>>i)&1);
function firstThree(V){
 const rows=[];
 for(let j=0;j<3;j++){
  const [a,b]=[[1n,0n],[0n,1n],[1n,1n]][j];
  for(const [f,g] of V[j]){
   const q=[...ids(f),...ids(g).map(i=>i+5)],u=q[0];
   for(const v of q.slice(1)){
    const R=Array(20).fill(0n);R[u]=a;R[v]=-a;R[u+10]=b;R[v+10]=-b;
    rows.push([...R.slice(1,10),...R.slice(11)]);
   }
  }
 }
 return rows;
}
const grade=(i,j)=>Array.from({length:18},(_,k)=>k===i?1n:k===j?-1n:0n);
const short=[[2,-1],[7,-1],[8,1],[12,1]];
assert.equal(patterns.length,12);
for(let i=0;i<patterns.length;i++){
 const M=firstThree(patterns[i].views);
 assert.deepEqual(patterns[i].views[0],[[1,3],[6,4],[8,8],[16,16]]);
 const rowCombos=[
  [[2,1]],
  i<8?[[2,-1],[12,1]]:[[7,1]],
  [[0,-1],[1,1]],
  i<8?short.map(([r,c])=>[r,[0,1,4,6].includes(i)?c:-c]):
       [[([8,8,10,9])[i-8],-1],[([9,9,11,10])[i-8],1]]
 ];
 const targets=[grade(0,1),grade(9,10),grade(4,5),grade(13,14)];
 for(let j=0;j<targets.length;j++){
  const found=Array.from({length:18},(_,k)=>rowCombos[j].reduce((s,[r,c])=>s+BigInt(c)*M[r][k],0n));
  assert.deepEqual(found,targets[j]);
 }
}
console.log('12 first-three-view patterns, 48 exact integer row identities; all force F1=F2 and G0=G1');
