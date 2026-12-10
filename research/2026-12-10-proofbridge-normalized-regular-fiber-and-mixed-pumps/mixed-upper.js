'use strict';
const assert=require('node:assert/strict');
const I=[0,1], s=null, copy=(w,k)=>Array.from({length:k},()=>w).flat();
function words(a,h=Math.floor((a-3)/2)){
 const D=a+1,T=a+2,J=[0,a],B=[D,1],L=[0,T],F=[a,1],E=[T,1];
 const Q=Array(a-3).fill(I), r=(x,k)=>Array(k).fill(x);
 const U=[...Q,J,B,B,...r(I,a-4),L];
 for(let j=0;j<=a-5;j++)U.push(J,...r(I,j),B,B,B,...r(I,a-5-j),L);
 U.push(J,...r(I,a-4),B,B,s,J,...r(I,a-3),B,s);
 const e=a-2*h-3,V=[...Q];assert(h>=2&&e>=0);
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
function opt(a,m){
 const K=Math.floor((a-3)/2),s=K-1,X=2*(a-2),M=m-1,F=Math.floor(M/2);
 const x=Math.floor(s*F/(X*(s+1))),Y=Math.min(X*x,F-X*x);
 const P=2*(X*x+Y),C=(4*a*a+a-17)*x+(2*a+5)*Y;
 const G=(3*a-7)*x+Y,N=a+1+(a+3)*M-G;
 assert(Y>=Math.ceil(X*x/s)&&P<=M);assert.equal(N,a+1+C+(M-P)*(a+3));
 return {K,s,X,x,Y,P,C,G,N,r:M-P};
}
let arithmetic=0,closed=0,Vopen=0,strictFirst=0;
for(let a=7;a<=100;a++)for(let j=0;j<=7*a;j++){
 const m=j+1,{X,s,G}=opt(a,m);let brute=-1;
 for(let x=0;2*X*x<=j;x++)for(let Y=Math.ceil(X*x/s);Y<=X*x&&2*(X*x+Y)<=j;Y++){
  const score=(3*a-7)*x+Y;if(brute<score)brute=score;
 }
 assert.equal(brute,G);arithmetic++;
}
for(let a=7;a<=50;a++){
 const K=Math.floor((a-3)/2),s=K-1,X=2*(a-2);
 const Pmin=2*(X+Math.ceil(X/s)),Popt=2*(X*(s/gcd(s,X))+X/gcd(s,X));
 const {U,Z,W,B}=words(a),VV=Array.from({length:K-1},(_,i)=>words(a,2+i).V);
 for(const w of VV){columnGraph(w,a,true);Vopen++;}
 if(Pmin<Popt){assert(opt(a,Pmin+1).N<a+1+Pmin*(a+3));strictFirst++;}
 for(const m of [1,2,Pmin,Pmin+1,Pmin+2,Popt+1,2*Pmin+3]){
  const {x,Y,r,N}=opt(a,m),z=(a-1)*x+Y;
  let charge=X*x;
  const pump=[...copy(U,x)];
  for(let j=0;j<Y;j++){
   const u=Math.min(s,charge-(Y-j-1));assert(u>=1&&u<=s);charge-=u;
   pump.push(...VV[u-1]);
  }
  assert.equal(charge,0);pump.push(...copy(Z,z));
  const word=[B,I,...pump,...copy(W,r),...Array(a-1).fill(I)];
  assert.deepEqual(counts(word,a),{p:[a*m,-(a+1)*m,0,m,0],N});
  columnGraph(word,a,false);closed++;
 }
}
assert.equal(opt(12,55).N,787);
console.log(JSON.stringify({arithmetic,closed,Vopen,strictFirst,example:{a:12,m:55,bound:opt(12,55).N}}));
