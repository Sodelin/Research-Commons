'use strict';
const assert = require('node:assert/strict');
const A = [0,5,15,35].map(BigInt);
const slopes5 = [0,1,5].map(BigInt); // forms y, y+x/5, y+x
function permutations(p) {
  if (!p.length) return [[]];
  return p.flatMap((x,i)=>permutations(p.filter((_,j)=>j!==i)).map(q=>[x,...q]));
}
function parity(p) {
  let k=0; for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++)if(p[i]>p[j])k++;
  return k%2 ? -1n:1n;
}
function insert(map,p,c){map.set(p,(map.get(p)||0n)+c);}
const rows=A.map((a,j)=>{
 const B=A.filter((_,i)=>i!==j),R=new Map();
 for(const p of permutations([0,1,2])){
   const e=p.reduce((s,i,k)=>s+slopes5[k]*B[i]/5n,0n);
   insert(R,e,(j%2 ? -1n:1n)*parity(p));
 }
 return [...R].filter(([_,w])=>w!==0n).sort(([a],[b])=>a<b?-1:1);
});
assert.equal(rows.filter(r=>r.length>0).length,4);
for(const R of rows)assert.equal(R.reduce((s,[_,w])=>s+w,0n),0n);
for(const s of slopes5){
 const measure=new Map();
 for(let j=0;j<4;j++)for(const [y,w]of rows[j])insert(measure,5n*y+s*A[j],w);
 assert([...measure.values()].every(w=>w===0n));
}
for(let j=0;j<3;j++){
 const [yl,wl]=rows[j][0], [yr,wr]=rows[j+1][0];
 const [zl,vl]=rows[j].at(-1), [zr,vr]=rows[j+1].at(-1);
 assert.equal(5n*(zr-zl),-slopes5[j]*(A[j+1]-A[j]));
 assert.equal(5n*(yr-yl),-slopes5[2-j]*(A[j+1]-A[j]));
 assert.equal(vl,-vr); assert.equal(wl,-wr);
}
console.log('Exact signed atomic cofactor switch; all four views vanish; both extreme chains match.');
for(let i=0;i<4;i++)console.log('x='+A[i]+': '+rows[i].map(([q,v])=>q+':'+v).join(', '));
