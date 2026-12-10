'use strict';
const assert=require('node:assert/strict');
const a=+(process.env.A||11),D=a+1,T=a+2,W=a+3;
const expected={"11":[226930,186898],"12":[362047,298703],"13":[559858,462843],"14":[842316,697889],"15":[1236792,1027099],"16":[1776894,1479159]};assert(expected[a]);
const N=4*D+4,M=Array(W).fill(0),P=M.slice(),pP=P.slice(),pM=P.slice(),found=[];
P[0]=4*a;P[a]=2;P[D]=4;P[T]=2;M[1]=4*D;M[a]=2;M[T]=2;
let base=1,code=0;
for(const t of [0,a,D,T]){pP[t]=base;code+=P[t]*base;base*=P[t]+1;}
for(const t of [1,a,T]){pM[t]=base;code+=M[t]*base;base*=M[t]+1;}
const possible=[];
for(const A of [0,a,D,T])for(const B of [1,a,T])if(A!==B)possible.push([A,B,(A===a)-(B===a),(A===T)-(B===T)]);
function flag(ms,t,b){
 if(t&&b){const d=t>0?(b>0?1:0):b<0?2:4;if(!d||ms&d)return -1;return ms|d;}
 if(t){if(t<0||ms&8)return -1;return ms|8;}
 if(b){if(b>0||ms&16)return -1;return ms|16;}
 return ms;
}
const seen=new Set(),path=[],CAP=+(process.env.CAP||6200000);
let visits=0,aborted=false;
const key=(v,c,prev,ms)=>String.fromCharCode(...v)+','+c+','+prev+','+ms;
function go(v,c,n,prev,ms){
 if(++visits>CAP){aborted=true;return false;}
 const z=key(v,c,prev,ms);if(seen.has(z))return false;seen.add(z);
 let fa=W,fb=W,live=0;
 for(const t of [0,a,D,T])if(P[t]){fa=t;break;}
 for(const t of [1,a,T])if(M[t]){fb=t;break;}
 for(let i=0;i<W;i++){
  if(v[i]>=2){live++;if(v[i]%2===0?i<fb:i<fa)return false;}
 }
 if(live>2*n)return false;
 function advance(w,A,B,c,n,pr,mask){
  if(w[0]>=2)return false;
  w.shift();for(let i=0;i<W-1;i++)if(w[i]>=2)w[i]-=2;w.push(0);
  path.push(A<0?null:[A,B]);
  if(go(w,c,n,pr,mask))return true;
  path.pop();return false;
 }
 for(const [A,B,sa,st] of possible)if(P[A]&&M[B]){
  const next=flag(ms,prev,sa);if(next<0)continue;
  const va=v[A],vb=v[B];
  if((va&&(va<2||va%2===0))||(vb&&(vb<2||vb%2===1)))continue;
  const x=va===0?-1:(va-3)>>1,y=vb===0?-1:(vb-2)>>1;
  if(x===B){
   if(n===1&&live===2&&flag(next,st,0)===31){path.push([A,B]);return true;}
   continue;
  }
  const X=x<0?A:x,Y=y<0?B:y,w=v.slice();w[A]=w[B]=1;w[X]=2+2*Y;w[Y]=3+2*X;
  P[A]--;M[B]--;
  if(advance(w,A,B,c-pP[A]-pM[B],n-1,st,next))return true;
  M[B]++;P[A]++;
  if(aborted)return false;
 }
 const sk=flag(ms,prev,0);if(sk>=0&&v[0]<2&&live!==0){if(advance(v.slice(),-1,-1,c,n,0,sk))return true;}
 return false;
}
const ok=go(new Array(W).fill(0),code,N,0,0);
assert(!ok&&!aborted);assert.deepEqual([visits,seen.size],expected[a]);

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

const {W:unit,B}=words(a),D0=a+1,T0=a+2;
const cyclic=[[0,a],...Array(a-1).fill(I),[D0,1],[T0,1],[D0,1],...Array(a-3).fill(I),[a,1],I,[D0,1],...Array(a-3).fill(I),[0,T0],[0,a],I,I,[a,1],I];
let row=0;const map=new Map();
for(let i=0;i<cyclic.length;i++){
 assert(!map.has(row));
 map.set(row,[cyclic[i][0],cyclic[(i+cyclic.length-1)%cyclic.length][1]]);
 row+=cyclic[i][0]-cyclic[i][1];
}
assert.equal(row,0);
const bottom=Math.min(...map.keys()),top=Math.max(...map.keys()),seed=[];
for(let i=bottom;i<=top;i++)seed.push(map.get(i)||null);
assert.equal(bottom,-2*a+1);assert.deepEqual(seed.slice(0,2),[B,I]);
assert.deepEqual(counts(seed,a),{p:[3*a,-3*D0,0,3,0],N:3*D0+3});
columnGraph(seed,a,false);columnGraph(unit,a,true);
assert.deepEqual(counts(unit,a),{p:[a,-D0,0,1,0],N:a+3});
const winner=[...seed.slice(0,2),...unit,...seed.slice(2)];
assert.deepEqual(counts(winner,a),{p:[4*a,-4*D0,0,4,0],N:4*D0+5});
columnGraph(winner,a,false);
console.log(JSON.stringify({a,m:4,excluded:N,visits,memo:seen.size,exact:winner.filter(Boolean).length}));
