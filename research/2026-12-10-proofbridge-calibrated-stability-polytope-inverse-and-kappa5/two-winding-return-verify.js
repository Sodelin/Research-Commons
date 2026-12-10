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

let checks=0,loops=0;
for(let a=5;a<=60;a++){
 const D=a+1,T=a+2,J=[0,a],E=[T,1],F=[a,1],B=[D,1],L=[0,T];
 const R=(t,n)=>Array(n).fill(t);
 const pref=R(I,a-3);
 const V1=[...pref,J,E,F,I,J,...R(s,a-5),I,I,B,s],
       Z0=[...pref,L,F,...R(s,a-2),B,s],
       W0=[...pref,J,B,...R(s,a-2),L,F,...R(s,a-2),E,s,I];
 const pump=[...V1,...Z0];for(const w of [V1,Z0,W0,pump]){columnGraph(w,a,true);loops++;}
 assert.deepEqual(counts(pump,a),{p:[2*a,-2*D,0,2,0],N:2*D+3});
 for(let m=1;m<=11;m++){
  const k=Math.floor((m-1)/2),e=(m-1)%2,word=[B,I,...copy(pump,k),...copy(W0,e),...R(I,a-1)],
        N=m*D+Math.floor((3*m-2)/2);
  assert.deepEqual(counts(word,a),{p:[a*m,-D*m,0,m,0],N});columnGraph(word,a,false);checks++;
 }
}
console.log(JSON.stringify({openChecks:loops,physicalCycles:checks,a:[5,60],m:[1,11]}));
