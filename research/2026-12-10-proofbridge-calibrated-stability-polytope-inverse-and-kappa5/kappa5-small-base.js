'use strict';
const assert=require('node:assert/strict');
function run(a,big,uGoal,CAP){
 assert(a>=5&&a<=17);
 const D=a+1,T=a+2,W=a+3,m=5,N=m*D+5,P=Array(W).fill(0),M=P.slice(),pP=P.slice(),pM=P.slice();
 P[a]=M[a]=big===0?3:2;P[T]=M[T]=big===1?3:2;P[D]=m;
 let base=1,first=0;
 for(const t of [a,D,T]){pP[t]=base;first+=P[t]*base;base*=P[t]+1;}
 for(const t of [a,T]){pM[t]=base;first+=M[t]*base;base*=M[t]+1;}
 // ++, --, up, down, unmatched a, unmatched T.
 const target=big===0?(uGoal?[1,0,1,2,2,0]:[2,1,0,1,2,0]):(uGoal?[0,1,1,2,0,2]:[1,2,0,1,0,2]);
 const place=[];let product=1,final=0;
 for(const n of target){place.push(product);final+=n*product;product*=n+1;}
 assert(base<=1024&&product<=64);
 const marks=[];
 for(const A of [0,a,D,T])for(const B of [1,a,T])if(A!==B){
  marks.push({A,B,sa:(A===a)-(B===a),st:(A===T)-(B===T)});
 }
 function type(t,p){
  if(t&&p)return t>0?(p>0?0:2):p<0?1:3;
  if(t)return t>0?5:-2;
  if(p)return p<0?4:-2;
  return -1;
 }
 function bump(mask,e){
  if(e<0)return e===-1?mask:-1;
  if(Math.floor(mask/place[e])%(target[e]+1)===target[e])return -1;
  return mask+place[e];
 }
 const path=[];let visits=0,abort=false;

 const L=1<<(a<10?18:big===0&&!uGoal?24:23),maskL=L-1,mem0=new Uint32Array(L),mem1=new Uint32Array(L),mem2=new Uint32Array(L),mem3=new Uint32Array(L),memK=new Uint32Array(L);
 let stored=0;
 function duplicate(v,c,mask,old,prevType,need){
  const z=[0,0,0,0];
  for(let j=0;j<W-1;j++)z[Math.floor(j/5)]|=v[j]<<(6*(j%5));
  const k=((((c*64+mask)*3+old+1)*8+prevType+2)*2+(+need))+1;
  let b=(Math.imul(z[0],0x9e3779b1)^Math.imul(z[1],0x85ebca77)^Math.imul(z[2],0x7feb352d)^Math.imul(z[3],0x846ca68b)^Math.imul(k,0x165667b1))|0;
  b=Math.imul(b^(b>>>16),0x7feb352d);b=Math.imul(b^(b>>>15),0x846ca68b);
  let j=(b^(b>>>16))&maskL;
  while(memK[j]){
   if(memK[j]===k&&mem0[j]===z[0]&&mem1[j]===z[1]&&mem2[j]===z[2]&&mem3[j]===z[3])return true;
   j=(j+1)&maskL;
  }
  if(++stored>Math.floor(3*L/4)){abort=true;return true;}
  memK[j]=k;mem0[j]=z[0];mem1[j]=z[1];mem2[j]=z[2];mem3[j]=z[3];return false;
 }

 function go(v,c,old,mask,prevType,need){
  if(++visits>CAP){abort=true;return false;}
  if(duplicate(v,c,mask,old,prevType,need))return false;
  if(v[0]>=2&&v[0]%2===0)return false;
  let live=0;for(const x of v)if(x>=2)live++;
  function fwd(w,L,c,prev,nm,t,req){
   if(w[0]>=2)return false;
   w.shift();for(let i=0;i<W-1;i++)if(w[i]>=2)w[i]-=2;w.push(0);
   path.push(L);if(go(w,c,prev,nm,t,req))return true;path.pop();return false;
  }
  for(const {A,B,sa,st} of marks){
   if((A!==0&&!P[A])||(B!==1&&!M[B]))continue;
   if(need&&sa!==-1)continue;
   const t=type(old,sa),next=bump(mask,t);if(next<0)continue;
   if(t===2){
    if(big===0&&(prevType!==4||A!==0))continue;
    if(big===1&&(prevType!==5||A!==T))continue;
   }
   const va=v[A],vb=v[B];
   if((va&&(va<2||va%2===0))||(vb&&(vb<2||vb%2===1)))continue;
   const x=va===0?-1:(va-3)>>1,y=vb===0?-1:(vb-2)>>1,cc=c-pP[A]-pM[B];
   if(x===B){
    if(cc===0&&live===2&&bump(next,type(st,0))===final){path.push([A,B]);return true;}
    continue;
   }
   const X=x<0?A:x,Y=y<0?B:y,w=v.slice();w[A]=w[B]=1;w[X]=2+2*Y;w[Y]=3+2*X;
   if(A)P[A]--;if(B!==1)M[B]--;
   if(fwd(w,[A,B],cc,st,next,t,t===2&&big===0))return true;
   if(A)P[A]++;if(B!==1)M[B]++;
   if(abort)return false;
  }
  if(!need&&v[0]<2&&live>0){
   const t=type(old,0),next=bump(mask,t);
   if(next>=0&&fwd(v.slice(),null,c,0,next,t,false))return true;
  }
  return false;
 }
 const yes=go(Array(W).fill(0),first,0,0,-1,false),ans={a,big,uGoal,yes,abort,visits,memo:stored};
 if(yes){
  const pos=new Map(),neg=new Map(),p=Array(W).fill(0);
  path.forEach((z,r)=>{if(z){const [A,B]=z;assert(!pos.has(r+A)&&!neg.has(r+B));pos.set(r+A,r);neg.set(r+B,r);p[A]++;p[B]--;}});
  assert.equal(pos.size,N);assert.equal(neg.size,N);assert.equal(p[0],a*m);assert.equal(p[1],-D*m);assert.equal(p[D],m);
  for(const i of [a,T])assert.equal(p[i],0);
  const q=new Map([...pos].map(([c,r])=>{assert(neg.has(c));return [r,neg.get(c)];})),r0=q.keys().next().value,h=new Set();let r=r0;
  while(!h.has(r)){assert(q.has(r));h.add(r);r=q.get(r);}assert.equal(h.size,N);assert.equal(r,r0);
  ans.word=path;
 }
 return ans;
}

const expected=[[5,0,0,6473,5457],[5,0,1,2465,2075],[5,1,0,5126,4216],[5,1,1,2757,2219],[6,0,0,17272,14664],[6,0,1,5636,4772],[6,1,0,12218,9901],[6,1,1,5772,4600],[16,0,0,8119153,7136775],[17,0,1,2278015,1959839],[17,1,0,3438019,2835315],[17,1,1,780257,630795]];
const out=[];
for(const [a,b,u,w,v] of expected){
 const z=run(a,b,u,20000000);assert(!z.abort&&!z.yes);
 assert.deepEqual([z.visits,z.memo],[w,v]);out.push([a,b,u,z.visits,z.memo]);
 if(global.gc)global.gc();
}
console.log(JSON.stringify({rows:out,maxVisits:Math.max(...out.map(t=>t[3])),allImpossible:true}));
