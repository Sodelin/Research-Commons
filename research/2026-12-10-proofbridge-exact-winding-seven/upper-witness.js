'use strict';
const assert=require('node:assert/strict');
function verify(a){
 const D=a+1,T=a+2,I=[0,1],J=[0,a],E=[T,1],F=[a,1],L=[0,T],B=[D,1],S=null;
 const rep=(x,n)=>Array(n).fill(x),Q=rep(I,a-3);
 const V=[...Q,J,E,F,I,J,...rep(S,a-5),I,I,B,S];
 const Z=[...Q,L,F,...rep(S,a-2),B,S];
 const word=[B,I,...V,...Z,...V,...Z,...V,...Z,...rep(I,a-1)];
 const cols=new Map(),incoming=new Set(),sgn=new Map([0,1,a,D,T].map(s=>[s,0])),touched=new Set();
 let N=0,cross=0;
 for(let r=0;r<word.length;r++)if(word[r]){
  const [u,v]=word[r],x=r+u,y=r+v;
  assert(x!==y&&!cols.has(x)&&!incoming.has(y));
  cols.set(x,y);incoming.add(y);
  sgn.set(u,sgn.get(u)+1);sgn.set(v,sgn.get(v)-1);N++;
  if(word[r].includes(T)&&word[r+1]?.includes(a))cross++;
 }
 assert.equal(N,7*D+9);assert.equal(cross,6);
 assert.deepEqual([...sgn.values()],[7*a,-7*D,0,7,0]);
 const start=cols.keys().next().value;let u=start;
 while(!touched.has(u)){touched.add(u);assert(cols.has(u));u=cols.get(u);}
 assert(u===start&&touched.size===N&&incoming.size===N);
 return [a,N,cross];
}
const checked=Array.from({length:96},(_,i)=>verify(i+5));
assert.deepEqual(checked[5],[10,86,6]);assert.deepEqual(checked[22],[27,205,6]);
console.log(JSON.stringify({checked:checked.length,base:checked[0],gap10:checked[5],gap27:checked[22],last:checked.at(-1)}));
