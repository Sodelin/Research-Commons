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
function counts(word,a){
 const p=new Map([0,1,a,a+1,a+2].map(t=>[t,0]));let N=0;
 for(const x of word)if(x){const [A,B]=x;assert(p.has(A)&&p.has(B)&&A!==B);p.set(A,p.get(A)+1);p.set(B,p.get(B)-1);N++;}
 return {p:[...p.values()],N};
}
function columnGraph(word,a,open){
 const out=new Map(),inn=new Map(),L=word.length;
 function edge(x,y){assert(!out.has(x)&&!inn.has(y));out.set(x,y);inn.set(y,x);}
 word.forEach((t,r)=>{if(t)edge(r+t[0],r+t[1]);});
 if(open){
  edge(a-1,0);
  let x=L+a-1,count=0;
  while(out.has(x)){
   const y=out.get(x);out.delete(x);x=y;count++;
   if(x!==L)assert(x<L);
  }
  assert.equal(x,L);assert(count>1);assert.equal(out.size,0);
 }else{
  const start=out.keys().next().value;let x=start,count=0;
  while(out.has(x)){const y=out.get(x);out.delete(x);x=y;count++;}
  assert.equal(x,start);assert(count>1);assert.equal(out.size,0);
 }
}
const gcd=(a,b)=>b===0?a:gcd(b,a%b);
let openChecks=0,cycles=0,strict=0;
for(let a=7;a<=50;a++){
 const {U,V,Z,W,B}=words(a),h=Math.floor((a-3)/2),g=gcd(h-1,2*(a-2));
 const x=(h-1)/g,y=2*(a-2)/g,z=(a-1)*x+y;
 const P=4*(a-2)*h/g,C=x*(a*a-5)+y*(h*(a+3)+2)+z*a;
 assert.equal(4*(a-2)*h*(C-a*P),P*((a-2)*(9*h+1)+(h-1)));
 const oldP=8*(a-2), oldC=8*a*a+3*a-37;
 assert.equal(Math.sign(C*oldP-oldC*P),a<9?0:-1);if(a>=9)strict++;
 for(const [w,profile,N] of [[U,[1-a,3*a-7,3-a],a*a-5],[V,[-1,1,h],h*(a+3)+2],[Z,[1,1,-1],a],[W,[0,1,0],a+3]]){
  const h=counts(w,a);assert.deepEqual(h.p.slice(2),profile);assert.equal(h.N,N);columnGraph(w,a,true);openChecks++;
 }
 const pump=[...copy(U,x),...copy(V,y),...copy(Z,z)];
 const expected=(m)=>[a*m,-(a+1)*m,0,m,0];
 assert.deepEqual(counts(pump,a),{p:expected(P),N:C});columnGraph(pump,a,true);openChecks++;
 for(const [k,r] of [[0,0],[0,1],[0,Math.min(P-1,3*a)],[1,0],[1,1],[2,2],[2,Math.min(P-1,3*a)]]){
  const m=1+k*P+r,N=a+1+k*C+r*(a+3),word=[B,I,...copy(pump,k),...copy(W,r),...Array(a-1).fill(I)];
  assert.deepEqual(counts(word,a),{p:expected(m),N});columnGraph(word,a,false);cycles++;
 }
}
console.log(JSON.stringify({aMin:7,aMax:50,openChecks,cycles,strict}));
