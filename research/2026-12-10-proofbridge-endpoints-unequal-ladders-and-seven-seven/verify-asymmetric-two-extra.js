'use strict';
const assert=require('node:assert/strict');
function bruteTwo(m,t1,t2,cap=12000000){
 const P=new Map([[0,2*m],[3,m]]),Q=new Map([[1,3*m]]);
 for(const t of [t1,t2]){P.set(t,(P.get(t)||0)+1);Q.set(t,(Q.get(t)||0)+1);}
 const plus=[...P],minus=[...Q],N=3*m+2;
 const rows=new Set(),cols=new Set(),path=[];
 let visits=0,aborted=false;
 function go(i,r){
  if(++visits>cap){aborted=true;return false;}
  if(i===N)return r===0;
  if(rows.has(r))return false;
  rows.add(r);
  for(const pa of plus)if(pa[1]>0){
   const a=pa[0],c=r+a;
   if(cols.has(c))continue;
   cols.add(c);pa[1]--;
   for(const qb of minus)if(qb[1]>0&&(i>0||qb[0]===t1)){
    const b=qb[0],next=c-b;
    if(i===N-1?next!==0:rows.has(next))continue;
    qb[1]--;path.push([a,b]);
    if(go(i+1,next))return true;
    path.pop();qb[1]++;
    if(aborted)break;
   }
   pa[1]++;cols.delete(c);
   if(aborted)break;
  }
  rows.delete(r);return false;
 }
 const yes=go(0,0);
 return {yes,visits,aborted,word:yes?path.slice():null};
}
function signed(p,expect){
 for(const [a,n] of p)assert.equal(n,expect.get(a)||0);
 for(const [a,n] of expect)assert.equal(p.get(a),n);
}
function checkSteps(m,t,steps){
 let r=0;const rows=new Set(),cols=new Set(),hist=new Map();
 for(const [a,b] of steps){
  const c=r+a;assert(!rows.has(r));rows.add(r);assert(!cols.has(c));cols.add(c);
  hist.set(a,(hist.get(a)||0)+1);hist.set(b,(hist.get(b)||0)-1);r=c-b;
 }
 assert.equal(r,0);assert.equal(steps.length,3*m+2);
 signed(hist,new Map([[0,2*m],[1,-3*m],[3,m]]));
 assert.equal(steps.filter(([a])=>a===t).length,2);
 assert.equal(steps.filter(([,b])=>b===t).length,2);
}
function add(s,a,b,n){for(let j=0;j<n;j++)s.push([a,b]);}
function ordinary(s,u,d){for(let i=0;i<=u;i++){if(i)add(s,3,1,1);add(s,0,1,Number(d(i)));}}
function band(R,m,sign){
 const F=Math.floor((2*R-1)/3),s=[],t=1+sign*R;
 if(sign===1){
  const u=m-F,P=Math.floor(3*u/2),Q=Math.floor(3*F/2);
  s.push([t,1]);ordinary(s,u,i=>i%2===1);
  s.push([t,1]);add(s,0,1,P);
  s.push([0,t]);add(s,0,1,Q-2);
  s.push([0,t]);ordinary(s,F,i=>i<F&&i%2===0);
 } else {
  const u=m-F-1,P=Math.floor(3*u/2),Q=Math.floor(3*F/2)-2;
  s.push([3,t]);ordinary(s,u,i=>i%2===1);
  s.push([3,t]);add(s,0,1,P+3);
  s.push([t,1]);add(s,0,1,Q+1);
  s.push([t,1]);ordinary(s,F-1,i=>i%2===0);
 }
 checkSteps(m,t,s);
}
function radiusTwo(m){
 const s=[[4,2],[1,2]],block=[[4,2],[0,4],[1,2],[4,0],[1,2]];
 for(let j=1;j<m;j++)s.push(...block);s.push([1,2]);
 const inv=new Map(),hist=new Map(),plusCols=new Set();
 for(let r=0;r<s.length;r++){
  const [a,b]=s[r];assert(!inv.has(r+b));inv.set(r+b,r);
  assert(!plusCols.has(r+a));plusCols.add(r+a);
  hist.set(a,(hist.get(a)||0)+1);hist.set(b,(hist.get(b)||0)-1);
 }
 const seen=new Set();let r=0;
 for(let i=0;i<s.length;i++){
  assert(!seen.has(r));seen.add(r);r=inv.get(r+s[r][0]);assert(r!==undefined);
 }
 assert.equal(r,0);assert.equal(s.length,5*m-2);
 signed(hist,new Map([[1,2*m],[2,-3*m],[4,m]]));
}
const data=[[3,[2,3]],[4,[4,5]],[5,[6,7]],[6,[6,7,8,9]],[7,[8,9,10,11]]];
let cases=0,visits=0,bandWitnesses=0;
for(const [R,list] of data)for(const m of list){
 const yes=[];
 for(let t=1-R;t<=1+R;t++)for(let u=t;u<=1+R;u++){
  if(Math.abs(t-1)+Math.abs(u-1)<m+1)continue;
  const result=bruteTwo(m,t,u);
  assert(!result.aborted,JSON.stringify({R,m,t,u}));
  cases++;visits+=result.visits;
  if(result.yes)yes.push([t,u]);
 }
 assert.deepEqual(yes,R===3&&m===2?[[-2,2],[-2,4],[-1,3],[-1,4]]:[]);
}
for(let R=4;R<=100;R++){
 const F=Math.floor((2*R-1)/3);
 for(let m=F+1;m<=2*F-1;m++){
  band(R,m,1);band(R,m,-1);bandWitnesses+=2;
 }
}
for(let m=1;m<=250;m++)radiusTwo(m);
console.log(JSON.stringify({cases,visits,bandWitnesses,radiusTwoWitnesses:250}));
