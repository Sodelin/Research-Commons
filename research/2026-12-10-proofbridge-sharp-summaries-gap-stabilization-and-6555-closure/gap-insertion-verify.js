'use strict';
const assert=require('node:assert/strict');
const I=[0,1], s=null, copy=(w,k)=>Array.from({length:k},()=>w).flat();
function words(a){
 const D=a+1,T=a+2,J=[0,a],B=[D,1],L=[0,T],F=[a,1],E=[T,1];
 const Q=Array(a-3).fill(I), r=(x,k)=>Array(k).fill(x);
 const U=[...Q,J,B,B,...r(I,a-4),L];
 for(let j=0;j<=a-5;j++)U.push(J,...r(I,j),B,B,B,...r(I,a-5-j),L);
 U.push(J,...r(I,a-4),B,B,s,J,...r(I,a-3),B,s);
 const h=Math.floor((a-3)/2),e=(a+1)%2,V=[...Q];
 for(let j=0;j<h;j++)V.push(J,...r(I,2*j),E,F,...r(I,a-4-2*j-(j===h-1?e:0)));
 V.push(J,...r(s,e),...r(I,a-3-e),B,s);
 const Z=[...Q,L,F,...r(s,a-2),B,s];
 const W=[...Q,J,B,...r(s,a-2),L,F,...r(s,a-2),E,s,I];
 return {U,V,Z,W,B,D,T};
}

const mod=(x,a)=>((x%a)+a)%a;
const fR=(j,r,a)=>j-Math.floor((j-r-1)/a),fC=(j,r,a)=>j-Math.floor((j-r-2)/a);
const index=(x,r,a,F)=>(a-1)*Math.floor(x/a)+F(mod(x,a),r,a);
function seed3(a){
 const D=a+1,T=a+2,ws=[[0,a],...Array(a-1).fill(I),[D,1],[T,1],[D,1],...Array(a-3).fill(I),[a,1],I,[D,1],...Array(a-3).fill(I),[0,T],[0,a],I,I,[a,1],I];
 const rows=new Map();let x=0;
 for(let i=0;i<ws.length;i++){
  assert(!rows.has(x));rows.set(x,[ws[i][0],ws[(i+ws.length-1)%ws.length][1]]);
  x+=ws[i][0]-ws[i][1];
 }
 assert.equal(x,0);const out=[];
 for(let x=Math.min(...rows.keys());x<=Math.max(...rows.keys());x++)out.push(rows.get(x)||null);
 return out;
}
function read(ws){const out=new Map();ws.forEach((x,r)=>{if(x)out.set(r,x);});return out;}
function literal(rows,a,m){
 const S=[0,1,a,a+1,a+2],plus=new Map(),minus=new Map(),P=Array(5).fill(0),M=P.slice();
 for(const [r,[A,B]] of rows){
  assert(A!==B&&S.includes(A)&&S.includes(B));
  assert(!plus.has(r+A)&&!minus.has(r+B));plus.set(r+A,r);minus.set(r+B,r);
  P[S.indexOf(A)]++;M[S.indexOf(B)]++;
 }
 assert.deepEqual(P.map((n,i)=>n-M[i]),[a*m,-(a+1)*m,0,m,0]);
 const f=new Map([...plus].map(([c,r])=>{assert(minus.has(c));return [r,minus.get(c)];}));
 const t=f.keys().next().value,v=new Set();let x=t;
 while(!v.has(x)){assert(f.has(x));v.add(x);x=f.get(x);}
 assert.equal(x,t);assert.equal(v.size,rows.size);
 return P.map((n,i)=>Math.min(n,M[i]));
}
function forbidden(rows,a){
 const F=new Set(),hasA=new Set(),hasT=new Set();
 for(const [x,[A,B]] of rows)for(const [off,sign] of [[A,1],[B,-1]]){
  if((off===0&&sign===1)||(off===1&&sign===-1))continue;
  const j=mod(x,a),v=off===0||off===a?0:off===a+2?2:1;
  F.add(j);F.add(mod(j+v-1,a));
  if(off===a)hasA.add(x);if(off===a+2)hasT.add(x);
 }
 return {F,C:[...hasT].filter(t=>hasA.has(t+1)).length};
}
function contract(rows,a,r,m){
 const res=new Map();let deleted=0;
 for(const [x,[A,B]] of rows){
  if(mod(x,a)===r){
   assert.deepEqual([A,B],[0,1]);assert.equal(rows.get(x+1)?.[0],0);deleted++;continue;
  }
  const xx=index(x,r,a,fR);
  let y=x+A;
  if(mod(y,a)===mod(r+1,a)){
   assert.equal(A,0);assert.deepEqual(rows.get(y-1),[0,1]);y--;
  }
  const yy=index(y,r,a,fC);
  assert.notEqual(mod(x+B,a),mod(r+1,a));
  const zz=index(x+B,r,a,fC);
  assert(!res.has(xx));res.set(xx,[yy-xx,zz-xx]);
 }
 assert.equal(deleted,m);
 assert.equal(res.size,rows.size-m);
 return res;
}

const gR=(j,s,a)=>j+Math.floor((j-s)/a),gC=(j,s,a)=>j+Math.floor((j-s-1)/a);
const ins=(x,s,a,g)=>(a+1)*Math.floor(x/a)+g(mod(x,a),s,a);
function seam(rows,a){
 const F=new Set(),hasA=new Set(),hasT=new Set();
 for(const [x,[A,B]] of rows)for(const [off,sign] of [[A,1],[B,-1]]){
  if(off===a||off===0&&sign===-1)F.add(mod(x,a));
  if(off===a+2)F.add(mod(x+1,a));
  if(off===a)hasA.add(x);if(off===a+2)hasT.add(x);
 }
 return {F,C:[...hasT].filter(t=>hasA.has(t+1)).length};
}
function insert(rows,a,s,m){
 const res=new Map();let extra=0;
 for(const [x,[A,B]] of rows){
  const X=ins(x,s,a,gR),Y=ins(x+A,s,a,gC),Z=ins(x+B,s,a,gC);
  assert(!res.has(X));
  if(A===0&&mod(x,a)===s){
   assert.equal(Y,X-1);assert(!res.has(X-1));
   res.set(X,[0,Z-X]);res.set(X-1,[0,1]);extra++;
  }else res.set(X,[Y-X,Z-X]);
 }
 assert.equal(extra,m);assert.equal(res.size,rows.size+m);return res;
}
const normalize=q=>[...q].sort((u,v)=>u[0]-v[0]).map(([x,w],_,all)=>[x-all[0][0],w]);
let local=0,physical=0,roundtrips=0;
for(let a=2;a<=40;a++)for(let s=0;s<a;s++){
 assert.equal(gR(s,s,a)-gC(s,s,a),1);
 assert.equal(gR(s+a,s,a)-gR(s,s,a),a+1);
 assert.equal(gC(s+a,s,a)-gC(s,s,a),a+1);
 for(let j=-a;j<=2*a;j++)for(let d=0;d<=2;d++){
  const marked=(d===0&&mod(j,a)===s)||(d===2&&mod(j+1,a)===s);
  assert.equal(gC(j+d,s,a)-gR(j,s,a)!==d,marked);
  local++;
 }
}
for(let a=15;a<=42;a++){
 const {W,B}=words(a),s0=[B,I,...Array(a-1).fill(I)],s1=[B,I,...W,...Array(a-1).fill(I)],s2=seed3(a),
       s3=[...s2.slice(0,2),...W,...s2.slice(2)];
 for(const [i,w] of [s0,s1,s2,s3].entries()){
  const m=i+1,Q=read(w),c=literal(Q,a,m),k=c.reduce((n,q)=>n+q,0),{F,C}=seam(Q,a);
  assert(C>=m-1);
  assert(F.size<=c[0]+2*(c[2]+c[4])-C);assert(F.size<=2*k-m+1);assert(F.size<a);
  for(let s=0;s<a;s++)if(!F.has(s)){
   const q=insert(Q,a,s,m);
   assert.deepEqual(literal(q,a+1,m),c);physical++;
   const r=mod(s-1,a+1);
   assert(!forbidden(q,a+1).F.has(r));
   const p=contract(q,a+1,r,m);
   assert.deepEqual(normalize(p),normalize(Q));roundtrips++;
  }
 }
}
console.log(JSON.stringify({localSeamChecks:local,physicalInsertions:physical,upDownRoundTrips:roundtrips}));
