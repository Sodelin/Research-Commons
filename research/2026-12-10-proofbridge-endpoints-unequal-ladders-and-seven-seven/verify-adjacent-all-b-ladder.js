'use strict';
const assert=require('node:assert/strict');
const add=(s,a,b,n)=>{assert(n>=0);for(let i=0;i<n;i++)s.push([a,b]);};
function O(s,b,u,f){for(let i=0;i<=u;i++){if(i)add(s,b+1,1,1);add(s,0,1,f(i)?b-1:0);}}
const psi=(b,u)=>b*u-(b-1)*Math.ceil(u/2);
function top(b,R){let F=0;while(psi(b,F+1)<=R-1)F++;return F;}
function verify(b,R,m,k,sign){
 const F=top(b,R),t=1+sign*R,s=[],u=[],P=[];
 assert.equal(k,Math.ceil((m-1)/(F-1)));
 if(sign===1){
  for(let i=0;i<k-1;i++)u.push(i?F-1:m-F-(k-2)*(F-1));
  for(const v of u){assert(v>=1&&v<=F-1);P.push(psi(b,v));s.push([t,1]);O(s,b,v,i=>i%2===1);}
  s.push([t,1]);add(s,0,1,P[k-2]);
  for(let j=k-3;j>=0;j--){s.push([0,t]);add(s,0,1,P[j]-1);}
  s.push([0,t]);add(s,0,1,psi(b,F)-2);
  s.push([0,t]);O(s,b,F,i=>i<F&&i%2===0);
 }else{
  for(let i=0;i<k-1;i++)u.push(i?F-2:m-k-(k-2)*(F-2)-(F-1));
  for(const v of u){assert(v>=0&&v<=F-2);P.push(psi(b,v));s.push([b+1,t]);O(s,b,v,i=>i%2===1);}
  s.push([b+1,t]);add(s,0,1,P[k-2]+b+1);
  for(let j=k-3;j>=0;j--){s.push([t,1]);add(s,0,1,P[j]+b);}
  s.push([t,1]);add(s,0,1,psi(b,F)-1);
  s.push([t,1]);O(s,b,F-1,i=>i%2===0);
 }
 let r=0;const rows=new Set(),cols=new Set(),hist=new Map();
 for(const [a,bn] of s){const cc=r+a;assert(!rows.has(r));rows.add(r);assert(!cols.has(cc));cols.add(cc);
  hist.set(a,(hist.get(a)||0)+1);hist.set(bn,(hist.get(bn)||0)-1);r=cc-bn;}
 assert.equal(r,0);assert.equal(s.length,(b+1)*m+k);
 for(const [a,n] of hist)assert.equal(n,a===0?b*m:a===1?-(b+1)*m:a===b+1?m:0);
 assert.equal(hist.get(0),b*m);assert.equal(hist.get(1),-(b+1)*m);assert.equal(hist.get(b+1),m);
 assert.equal(s.filter(([a])=>a===t).length,k);assert.equal(s.filter(([,bl])=>bl===t).length,k);
}
let cases=0;
for(let b=2;b<=12;b++)for(let R=b+2;R<=35;R++){
 const F=top(b,R);
 for(let k=2;k<=9;k++)for(let m=(k-1)*(F-1)+2;m<=k*(F-1)+1;m++){
  verify(b,R,m,k,1);verify(b,R,m,k,-1);cases+=2;
 }
}
console.log(JSON.stringify({cases}));
