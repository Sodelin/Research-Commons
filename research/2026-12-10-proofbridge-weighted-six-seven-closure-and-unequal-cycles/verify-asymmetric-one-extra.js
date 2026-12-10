'use strict';
const assert=require('node:assert/strict');
const T=(b,m)=>b*m+1-(b-1)*Math.ceil(m/2);

function oneBrute(b,m,g,t) {
 const counts=new Map([[0,b*m],[(b+1)*g,m]]);
 counts.set(t,(counts.get(t)||0)+1);
 const N=(b+1)*m+1;
 if(t===g)return [false,0];
 const rows=new Set(),cols=new Set();
 let nodes=0;
 // Every cyclic labeling can be rotated to place the sole exceptional minus
 // incidence on the first transition. plus offsets enumerate with multiplicity.
 function visit(i,r) {
  nodes++;
  if(i===N)return r===0;
  if(rows.has(r))return false;
  rows.add(r);
  const nextMinus=i===0?t:g;
  for(const [a,n] of counts)if(n>0){
   const col=r+a;
   if(cols.has(col))continue;
   cols.add(col);counts.set(a,n-1);
   if(visit(i+1,col-nextMinus))return true;
   counts.set(a,n);cols.delete(col);
  }
  rows.delete(r);return false;
 }
 return [visit(0,0),nodes];
}

function check(steps,a,b,m,g,t){
 const hist=new Map(),rows=new Set(),plusCols=new Set();
 let x=0;
 for(const [A,B] of steps){
  const col=x+A;
  assert(!rows.has(x));rows.add(x);
  assert(!plusCols.has(col));plusCols.add(col);
  hist.set(A,(hist.get(A)||0)+1);hist.set(B,(hist.get(B)||0)-1);
  x=col-B;
 }
 assert.equal(x,0);assert.equal(steps.length,(a+b)*m+1);
 const expected=new Map([[0,b*m],[a*g,-(a+b)*m],[(a+b)*g,a*m]]);
 for(const [v,w] of hist)assert.equal(w,expected.get(v)||0);
 for(const [v,w] of expected)assert.equal(hist.get(v),w);
 assert.equal(steps.filter(([A])=>A===t).length,1);
 assert.equal(steps.filter(([,B])=>B===t).length,1);
}
function add(steps,step,n){ for(let i=0;i<n;i++)steps.push(step); }
function lattice(b,m,delta,g){
 const t=g*(1+delta),d=Array.from({length:m+1},(_,i)=>i%2?b-1:0);
 if(delta>0)d.reverse();
 const steps=[[t,g]];
 add(steps,[0,g],T(b,m)-2);
 steps.push([0,t]);
 d.forEach((n,i)=>{if(i)steps.push([(b+1)*g,g]);add(steps,[0,g],n);});
 check(steps,1,b,m,g,t);
}
function offLattice(a,b,m,g,t){
 if(b===1){
  const w=(a+b)*g, tmp=offLattice(b,a,m,g,w-t);
  const steps=tmp.map(([A,B])=>[w-A,w-B]);check(steps,a,b,m,g,t);return steps;
 }
 const steps=[[t,a*g]];
 add(steps,[(a+b)*g,a*g],a*m);
 steps.push([0,t]);add(steps,[0,a*g],b*m-1);
 check(steps,a,b,m,g,t);return steps;
}
function gcd(a,b){return b?gcd(b,a%b):a;}
let cases=0,nodes=0,latticeCases=0,offCases=0;
for(let b=2;b<=6;b++)for(let m=2;m<=4;m++)for(let g=1;g<=2;g++){
 for(let delta=-g*(T(b,m)+2);delta<=g*(T(b,m)+2);delta++){
  const t=g+delta,[ok,n]=oneBrute(b,m,g,t);
  assert.equal(ok,delta%g!==0||Math.abs(delta)>=g*T(b,m),JSON.stringify({b,m,g,t}));
  cases++;nodes+=n;
 }
}
for(let b=2;b<=24;b++)for(let m=2;m<=35;m++)for(const e of [-1,1]){
 lattice(b,m,e*T(b,m),3);latticeCases++;
}
for(let a=1;a<=10;a++)for(let b=1;b<=10;b++)if(gcd(a,b)===1&&a+b>2)
 for(let m=2;m<=16;m++)for(let g=2;g<=3;g++)for(const e of [-1,1]){
  offLattice(a,b,m,g,a*g+e*(g*(a+b)+1));offCases++;
 }
console.log(JSON.stringify({cases,nodes,latticeCases,offCases}));
