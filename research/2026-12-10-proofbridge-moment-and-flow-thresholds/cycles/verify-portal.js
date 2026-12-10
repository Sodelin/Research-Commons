'use strict';
const assert=require('node:assert/strict');
const {graph}=require('./verify.js');
const Q=[-1,-2,-1,0,-3,-2,-1,-4,-2,-2,-5,-3,-1,-2,-1,-2,0,-3,-2,-2,0,-2,1,-2,-1,-1,-3,-2,-4,-3,-1,-3,0,-2,-1,-2,-2,-4,-4,-1,-1,-5,-2,2,0,-1,-2,1,-3,-3];
const out=graph();
const qSlack=e=>e.n+2*e.d[0]+e.d[1]+Q[e.u]-Q[e.v];
assert(out.every(e=>qSlack(e)>=0));
assert.equal(out.filter(e=>qSlack(e)===0).length,80);
function geom(tokens){
 const pos=new Map(),neg=new Map(),rows=new Set(),d=[0,0,0,0,0];
 tokens.forEach(([a,b],r)=>{
  if(a==='s')return;
  const p=Number(a),m=Number(b);
  assert(p!==m&&!pos.has(r+p)&&!neg.has(r+m));
  rows.add(r);pos.set(r+p,r);neg.set(r+m,r);d[p]++;d[m]--;
 });
 const next=new Map();
 for(const [col,row]of pos){assert(neg.has(col));next.set(row,neg.get(col));}
 const s=rows.values().next().value, seen=new Set();let r=s;
 while(!seen.has(r)){assert(next.has(r));seen.add(r);r=next.get(r);}
 assert.equal(r,s);assert.equal(seen.size,rows.size);
 return {d:[d[0],d[3],d[4]],n:rows.size};
}
const rep=(n,w)=>Array.from({length:n},()=>w).flat();
const A=['20','04','10','10'], J=['20','03','10'], C=['23','40','12','13'], E=['24','20'];
let count=0;
for(let t=0;t<=1;t++)for(let a=0;a<8;a++)for(let j=0;j<=1;j++)for(let c=0;c<8;c++)for(let e=0;e<8;e++){
 const prefix=t?['13']:['14','10'], tokens=c===e?
 [...prefix,'10',...rep(a,A),...rep(j+2*c,J),'10']:
 [...prefix,'30','13',...rep(c,C),...rep(e,E),'s',...rep(a,A),...rep(j,J),'10'];
 const check=geom(tokens);
 const z=[(t?-2:-3)-2*a-j-c-e,-t-j-2*c,(t?0:-1)-a+c-e];
 assert.deepEqual(check.d,z.map(x=>x+0));
 assert.equal(check.n,-2*z[0]-z[1]-2+Number(c!==e));
 count++;
}
console.log(JSON.stringify({edges:out.length,globalQTightEdges:80,literalPortalReplays:count}));
