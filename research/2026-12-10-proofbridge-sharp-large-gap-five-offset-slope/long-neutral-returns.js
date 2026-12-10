'use strict';
const assert=require('node:assert/strict');
// Interleaved coordinates R(r)=2r and C(c)=2c-1. The ordered
// constituent interval proof is in the companion README.
function build(n,a=5*n+7){
 assert(Number.isSafeInteger(n)&&n>=1&&Number.isSafeInteger(a)&&a>=5*n+7);
 const p=2*n+2,d=n+2,m=4*n+5,k=5*n+6,D=a+1,T=a+2,l=2*a+1;
 const SC=[],cut=Array.from({length:m-1},()=>[]);
 function cycle(s,W){
  const v=new Map();
  function add(x,y){assert(!v.has(x));v.set(x,y);}
  for(let i=0;i<W.length;i++){
   const [z,d,e]=W[i],x=z+2*s,y=x+d,q=W[(i+1)%W.length][0]+2*s;
   if(e!==undefined)cut[e].push(x);
   add(x,y);assert(y>=q);
   for(let z=y;z>q;z--)add(z,z-1);
  }
  assert.equal(new Set(v.values()).size,v.size);
  SC.push(v);
 }
 cycle(0,[[0,l,0],[2*a-3,1-2*a],[-2*a,l]]);
 for(let j=1;j<p;j++)cycle(1+(j-1)*D,[[0,l,j-1],[2*a,l,j],[4*a-3-4*j,1-2*a]]);
 const u=1+(p-1)*D, E=4*a+2*n+5, f=2*a+2*n+3, v=u+2*a+n+1;
 cycle(u,[[0,l,p-1],[2*a,l],[4*a,l],[E,-l,p],[f,1-2*a]]);
 for(let j=0;j<n-1;j++){
  const h=-2*n+2*j;
  cycle(v+j*a,[[1,-l,p+j],[h-2*a,l],[h,l],[h+2*a,l],[2*a+3,-l,p+j+1]]);
 }
 const w=v+(n-1)*a;
 cycle(w,[[1,-l,p+n-1],[-2*a-2,l],[-2,l],[2*a-2,l],[4*a-2,-2,p+n],[2*a+1,1-2*a]]);
 for(let j=1;j<=d;j++){
  const h=p+n+j-1, x=w+3*a-1+(j-1)*(2*a-1);
  const W=[[1,-2,h],[-2,l]];if(j<d)W.push([2*a-2,-2,h+1]);cycle(x,W);
 }
 assert.equal(SC.length,m);
 const V=new Map();
 for(let i=0;i<m;i++)for(const [z,y] of SC[i]){
  assert(!V.has(z), JSON.stringify({collision:z,old:V.get(z)?.[1],now:i,n,a}));
  V.set(z,[y,i]);
 }
 const Q=new Map([...V].map(([z,[y]])=>[z,y]));
 for(const X of cut){assert.equal(X.length,2);const [x,y]=X;const a=Q.get(x),b=Q.get(y);Q.set(x,b);Q.set(y,a);}

 // Literal reconstruction of the original cycle, including offset signs.
 const rows=new Map();
 for(const [x,y] of Q){
  assert.notEqual(x&1,y&1);
  const even=(x&1)===0,r=(even?x:y)/2,c=((even?y:x)+1)/2,t=c-r;
  let p=rows.get(r);if(!p){p=[];rows.set(r,p);}
  assert.equal(p[even?0:1],undefined);p[even?0:1]=t;
 }
 const R=[...rows].sort(([a],[b])=>a-b).map(([r,p])=>[r,...p]);
 const result=verifyRows(a,m,k,R), cuts=[R[0][0]+2,R.at(-1)[0]-(a-2)];
 assert.deepEqual(result.canceled,[0,0,3*n+4,0,2*n+2]);
 const signs=[0,0,0,0], sgn=(p,d)=>p?+(p[0]===d)-+(p[1]===d):0;
 for(const [r,p] of rows){const t=sgn(p,T),a0=sgn(rows.get(r+1),a);if(t&&a0)signs[t>0?(a0>0?0:2):(a0<0?1:3)]++;}
 assert.deepEqual(signs,[2*n+2,n,0,n+2]);
 assert.deepEqual(R.slice(0,2).map(([r,x,y])=>[r-R[0][0],x,y]),[[0,D,1],[1,0,1]]);
 for(let j=0;j<a-1;j++)assert.deepEqual(R[R.length-a+1+j],[cuts[1]+j,0,1]);
 for(const q of cuts){
  const P=R.filter(x=>x[0]<q&&x[0]+x[1]>=q).map(x=>x[0]+x[1]-q).sort((a,b)=>a-b);
  const B=R.filter(x=>x[0]<q&&x[0]+x[2]>=q).map(x=>x[0]+x[2]-q).sort((a,b)=>a-b);
  assert.deepEqual(P,[a-1]);assert.deepEqual(B,[0]);
 }
 return {n,a,m,k,signs,cuts,R};
}
function verifyRows(a,m,k,R){
 const menu=[0,1,a,a+1,a+2], p=Array(5).fill(0), n=p.slice(), perm=new Map(), minus=new Set(), rows=new Set();
 assert.equal(R.length,m*(a+1)+k);
 for(const [r,x,y] of R){
  const i=menu.indexOf(x),j=menu.indexOf(y);
  assert(Number.isSafeInteger(r)&&i>=0&&j>=0&&i!==j);
  assert(!rows.has(r)&&!perm.has(r+x)&&!minus.has(r+y));
  rows.add(r);perm.set(r+x,r+y);minus.add(r+y);p[i]++;n[j]++;
 }
 assert([...perm.keys()].every(c=>minus.has(c)));
 assert.deepEqual(p.map((v,i)=>v-n[i]),[m*a,-m*(a+1),0,m,0]);
 const first=perm.keys().next().value,seen=new Set();let c=first;
 while(!seen.has(c)){assert(perm.has(c));seen.add(c);c=perm.get(c);}
 assert(c===first&&seen.size===R.length);
 return {canceled:p.map((x,i)=>Math.min(x,n[i]))};
}
function repeat({a,m,k,cuts:[l,r],R},times){
 const prefix=R.filter(([x])=>x<l),mid=R.filter(([x])=>x>=l&&x<r),suffix=R.filter(([x])=>x>=r),span=r-l;
 const shift=(Y,s)=>Y.map(([p,x,y])=>[p+s,x,y]);
 const Y=[...prefix];
 for(let i=0;i<times;i++)Y.push(...shift(mid,i*span));
 Y.push(...shift(suffix,(times-1)*span));
 return verifyRows(a,1+times*(m-1),times*k,Y);
}
if(process.env.N!==undefined){
 const n=Number(process.env.N), a=Number(process.env.GAP??(5*n+7));
 const o=build(n,a);if(process.env.ROWS!=='1')delete o.R;console.log(JSON.stringify(o));
}else{
 let prototypes=0,sumWinding=0,repeatChecks=0;
 for(let n=1;n<=40;n++)for(const b of [0,1,5,23]){
  const o=build(n,5*n+7+b);prototypes++;sumWinding+=o.m;
  if(n<=12){repeat(o,2);repeat(o,3);repeatChecks+=2;}
 }
 console.log(JSON.stringify({prototypes,sumWinding,repeatChecks}));
}
