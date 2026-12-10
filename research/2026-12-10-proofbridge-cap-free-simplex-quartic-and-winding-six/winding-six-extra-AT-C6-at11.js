'use strict';
const assert=require('node:assert/strict');
function run(a,which,C,alpha,tau,UG,fp=0,fn=0,Lbits=23,CAP=18000000){
 const D=a+1,T=a+2,W=a+3,m=6,N=m*D+7,P=Array(W).fill(0),M=P.slice(),pP=P.slice(),pM=P.slice();
 P[a]=M[a]=3+(which==='A'); P[T]=M[T]=3+(which==='T');P[D]=m;
 const U_A=2*P[a]-C,U_T=2*P[T]-C;
 const tg=[P[T]-tau-UG,M[a]-(U_A-alpha)-UG,UG,P[a]-P[T]+tau-alpha+UG,U_A-alpha,alpha,U_T-tau,tau];
 assert(tg.every(x=>x>=0));
 let base=1,first=0;
 for(const t of [a,D,T]){pP[t]=base;first+=P[t]*base;base*=P[t]+1;}
 for(const t of [a,T]){pM[t]=base;first+=M[t]*base;base*=M[t]+1;}
 const places=[];let rad=1,final=0;
 for(const k of tg){places.push(rad);final+=k*rad;rad*=k+1;}
 const typeTab=Array.from({length:rad},(_,x)=>tg.map((k,i)=>Math.floor(x/places[i])%(k+1)===k?-1:x+places[i]));
 const upFree=Array.from({length:rad},(_,x)=>typeTab[x][2]>=0);
 const choices=[];
 for(const A of [0,a,D,T])for(const B of [1,a,T])if(A!==B)
  choices.push([A,B,(A===a)-(B===a),(A===T)-(B===T),pP[A],pM[B]]);
 function type(old,sa){
  if(old&&sa)return old>0?(sa>0?0:2):sa<0?1:3;
  if(old)return old>0?7:6;
  if(sa)return sa<0?4:5;
  return -1;
 }
 const L=1<<Lbits,ml=L-1,keys=new Uint32Array(L),m0=new Uint32Array(L),m1=new Uint32Array(L);
 assert(a===11&&((base*rad*3*4*6)*2)<2**32);
 let visits=0,stored=0,abort=false;const path=[];
 const capM=m*D,capP=m*a,special=[];
 for(let c=0;c<base;c++){
  let bm=0,ps=0,ms=0;
  for(const t of [a,D,T]){
   const Pused=pP[t]?P[t]-Math.floor(c/pP[t])%(P[t]+1):0,Mused=pM[t]?M[t]-Math.floor(c/pM[t])%(M[t]+1):0;
   bm+=(Pused-Mused)*t;ps+=Pused;ms+=Mused;
  }
  special.push([bm,ms-ps]);
 }
 function duplicate(v,c,mask,old,prev,pend,spent){
  let z0=0,z1=0;
  for(let j=0;j<6;j++){z0|=v[j]<<(5*j);z1|=v[j+6]<<(5*j);}
  const tail=v[W-2];
  if(old){assert(tail>=2);const mate=(tail-2)>>1;assert(mate<W-2&&((v[mate]-2)>>1)===W-2);}
  else assert.equal(tail,0);
  const key=((((c*rad+mask)*3+old+1)*4+prev)*6+pend)*2+spent+1;
  let h=Math.imul(key,0x165667b1);
  h=Math.imul(h^z0,0x9e3779b1);h=Math.imul(h^z1,0x9e3779b1);
  h=Math.imul(h^(h>>>16),0x7feb352d);h=Math.imul(h^(h>>>15),0x846ca68b);
  let j=(h^(h>>>16))&ml;
  while(keys[j]){
   if(keys[j]===key&&m0[j]===z0&&m1[j]===z1)return true;
   j=(j+1)&ml;
  }
  if(++stored>Math.floor(3*L/4)){abort=true;return true;}
  keys[j]=key;m0[j]=z0;m1[j]=z1;return false;
 }
 // pend=0 no previous mixed crossing; 5 previous down; 1..4 previous
 // up plus the two already supplied support bits (RR=1, CC=2).
 function resolve(pend,old,sa){
  if(!pend||pend===5)return 0;
  const bits=(pend-1)|(old>0&&sa===0?1:0)|(old===0&&sa<0?2:0);
  return 2-(bits&1)-(bits>>1);
 }
 function go(v,c,mask,old,prev,pend,spent){
  if(++visits>CAP){abort=true;return false;}
  if(v[0]>=2&&v[0]%2===0)return false;
  let live=0,F=0;for(let j=0;j<W;j++)if(v[j]>=2){live++;F+=j*(v[j]%2?-1:1);}
  const [bm,dm]=special[c],n1=bm-F,p0=n1+dm;
  if(n1<0||p0<0||n1>capM||p0>capP)return false;
  if(duplicate(v,c,mask,old,prev,pend,spent))return false;
  function fwd(w,L,cc,nm,zz,pr,pp,ss){
   if(w[0]>=2)return false;
   w.shift();for(let i=0;i<W-1;i++)if(w[i]>=2)w[i]-=2;w.push(0);
   path.push(L);if(go(w,cc,nm,zz,pr,pp,ss))return true;path.pop();return false;
  }
  for(const [A,B,sa,st,pc,mc] of choices){
   if(A!==0&&!P[A]||B!==1&&!M[B])continue;
   if(path.length===0&&(fp&&A!==[0,a,D,T][fp]||fn&&B!==[0,1,a,T][fn]))continue;
   const t=type(old,sa),nm=t<0?mask:typeTab[mask][t];if(nm<0)continue;
   if(pend&&(t===2||t===3))continue;
   const ns=spent+resolve(pend,old,sa),allow=C-5;
   if(ns>allow)continue;
   const newPend=t===2?prev+1:t===3?5:0;
   if(t===2&&ns+Math.min(resolve(newPend,st,0),resolve(newPend,st,-1))>allow)continue;
   const va=v[A],vb=v[B];
   if((va&&(va<2||va%2===0))||(vb&&(vb<2||vb%2===1)))continue;
   const x=va===0?-1:(va-3)>>1,y=vb===0?-1:(vb-2)>>1,cc=c-pc-mc;
   if(x===B){
    const ust=type(st,0),z=ust<0?nm:typeTab[nm][ust];
    if(cc===0&&live===2&&z===final&&ns+resolve(newPend,st,0)<=allow){path.push([A,B]);return true;}
    continue;
   }
   if(v[0]>=2&&A!==0)continue;
   const X=x<0?A:x,Y=y<0?B:y,w=v.slice();w[A]=w[B]=1;w[X]=2+2*Y;w[Y]=3+2*X;
   const newPrev=upFree[nm]?((t===4?1:0)|(t===7?2:0)):0;
   if(pc)P[A]--;if(mc)M[B]--;
   if(fwd(w,[A,B],cc,nm,st,newPrev,newPend,ns))return true;
   if(pc)P[A]++;if(mc)M[B]++;
   if(abort)return false;
  }
  if(v[0]<2&&live){
   const t=type(old,0),nm=t<0?mask:typeTab[mask][t],ns=spent+resolve(pend,old,0);
   if(nm>=0&&ns<=C-5&&fwd(v.slice(),null,c,nm,0,t===7&&upFree[nm]?2:0,0,ns))return true;
  }
  return false;
 }
 const yes=go(Array(W).fill(0),first,0,0,0,0,0),ans={a,which,C,alpha,tau,UG,fp,fn,yes,abort,visits,memo:stored};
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

const expected=[["A",0,0,0,5059719,3808572],["A",0,0,1,3973418,3041204],["A",0,0,2,569219,438007],["A",1,0,0,1954753,1447914],["A",1,0,1,3258108,2430918],["T",0,1,0,2901312,2156182],["T",0,1,1,5296814,4020184],["T",0,2,0,1892352,1371813],["T",0,2,1,1745147,1310763],["T",0,2,2,337092,248895]],out=[];
for(const [w,x,y,u,v,n] of expected){
 const r=run(11,w,6,x,y,u);assert(!r.yes&&!r.abort);
 assert.deepEqual([r.visits,r.memo],[v,n]);out.push(r);
 if(global.gc)global.gc();
}
console.log(JSON.stringify({rows:out.length,allImpossible:true,maxVisits:Math.max(...out.map(x=>x.visits)),maxKeys:Math.max(...out.map(x=>x.memo))}));
