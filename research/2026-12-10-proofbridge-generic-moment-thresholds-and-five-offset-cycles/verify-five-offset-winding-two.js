'use strict';
const assert=require('node:assert/strict');
const moves=[[0,0],[1,0],[0,1],[1,1],[1,2]];
const segment=(t,i,j)=>[[4*i,4*j],[4*(i+moves[t][0])-2,4*(j+moves[t][1])-2]];
const or=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
const cross=(a,b,c,d)=>or(a,b,c)*or(a,b,d)<0&&or(c,d,a)*or(c,d,b)<0;
const interior=(a,b,c)=>or(a,b,c)===0&&(c[0]-a[0])*(c[0]-b[0])+(c[1]-a[1])*(c[1]-b[1])<0;
let comparisons=0;
for(let t=0;t<5;t++){
 const [a,b]=segment(t,0,0),arr=[];
 for(let u=0;u<5;u++)for(let i=-3;i<=3;i++)for(let j=-3;j<=3;j++){
  if(t===u&&i===0&&j===0)continue;
  const [c,d]=segment(u,i,j);
  assert(!interior(a,b,c)&&!interior(a,b,d)&&!interior(c,d,a)&&!interior(c,d,b));
  if(cross(a,b,c,d))arr.push([u,i,j]);comparisons++;
 }
 assert.deepEqual(arr,t===4?[[1,0,1]]:t===1?[[4,0,-1]]:[]);
}
const gcd=(a,b)=>b?gcd(b,a%b):a;
const add=(s,a,b,n)=>{for(let i=0;i<n;i++)s.push([a,b]);};
let witnesses=0;
for(let a=3;a<=40;a++)for(let b=1;b<=40;b++)if(gcd(a,b)===1&&a!==b){
 const D=a+b,T=a+2*b,w=[[0,a]];
 add(w,0,b,a);w.push([T,b]);add(w,D,b,b);w.push([a,b]);add(w,0,b,a-2);add(w,D,b,b);w.push([0,T]);
 let r=0;const rows=new Set(),cols=new Set(),p=new Map(),P=new Map(),M=new Map();
 for(const [x,y] of w){
  const c=r+x;assert(!rows.has(r));rows.add(r);assert(!cols.has(c));cols.add(c);
  p.set(x,(p.get(x)||0)+1);p.set(y,(p.get(y)||0)-1);P.set(x,(P.get(x)||0)+1);M.set(y,(M.get(y)||0)+1);r=c-y;
 }
 assert.equal(r,0);assert.equal(w.length,2*D+2);
 for(const [x,n] of [[0,2*a],[a,0],[b,-2*D],[D,2*b],[T,0]])assert.equal(p.get(x)||0,n);
 for(const t of [a,T]){assert.equal(P.get(t),1);assert.equal(M.get(t),1);}
 witnesses++;
}
console.log(JSON.stringify({comparisons,witnesses}));
