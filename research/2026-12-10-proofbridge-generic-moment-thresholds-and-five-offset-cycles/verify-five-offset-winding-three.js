'use strict';
const assert=require('node:assert/strict');
const add=(s,a,b,n)=>{for(let i=0;i<n;i++)s.push([a,b]);};
const gcd=(a,b)=>b?gcd(b,a%b):a;
let witnesses=0;
for(let a=5;a<=60;a++)for(let b=1;b<=60;b++)if(gcd(a,b)===1&&a!==b){
 const D=a+b,T=a+2*b,w=[[0,a]];
 add(w,0,b,a-1);add(w,D,b,b);w.push([T,b]);add(w,D,b,b);add(w,0,b,a-3);
 w.push([a,b],[0,b]);add(w,D,b,b);add(w,0,b,a-3);
 w.push([0,T],[0,a]);add(w,0,b,2);w.push([a,b],[0,b]);
 let r=0;const rows=new Set(),cols=new Set(),p=new Map(),P=new Map(),M=new Map();
 for(const [x,y] of w){
  const c=r+x;assert(!rows.has(r));rows.add(r);assert(!cols.has(c));cols.add(c);
  p.set(x,(p.get(x)||0)+1);p.set(y,(p.get(y)||0)-1);P.set(x,(P.get(x)||0)+1);M.set(y,(M.get(y)||0)+1);r=c-y;
 }
 assert.equal(r,0);assert.equal(w.length,3*D+3);
 for(const [x,n] of [[0,3*a],[a,0],[b,-3*D],[D,3*b],[T,0]])assert.equal(p.get(x)||0,n);
 for(const [t,n] of [[a,2],[T,1]]){assert.equal(P.get(t),n);assert.equal(M.get(t),n);}
 witnesses++;
}
console.log(JSON.stringify({witnesses}));
