'use strict';
const assert=require('node:assert/strict');
function run(a,which,C,alpha,tau,UG,fp=0,fn=0,Lbits=23,CAP=18000000,jLo=0,jHi=0,eB=0){
 const D=a+1,T=a+2,W=a+3,m=6,N=m*D+7,P=Array(W).fill(0),M=P.slice(),pP=P.slice(),pM=P.slice();
 P[a]=M[a]=3+(which==='A'); P[T]=M[T]=3+(which==='T');P[D]=m+(which==='D');M[D]=+(which==='D');
 const U_A=2*P[a]-C,U_T=2*P[T]-C;
 const tg=[P[T]-tau-UG,M[a]-(U_A-alpha)-UG,UG,P[a]-P[T]+tau-alpha+UG,U_A-alpha,alpha,U_T-tau,tau];
 assert(tg.every(x=>x>=0));
 let base=1,first=0;
 for(const t of [a,D,T]){pP[t]=base;first+=P[t]*base;base*=P[t]+1;}
 for(const t of [a,D,T])if(M[t]){pM[t]=base;first+=M[t]*base;base*=M[t]+1;}
 const places=[];let rad=1,final=0;
 for(const k of tg){places.push(rad);final+=k*rad;rad*=k+1;}
 const typeTab=Array.from({length:rad},(_,x)=>tg.map((k,i)=>Math.floor(x/places[i])%(k+1)===k?-1:x+places[i]));
 const upFree=Array.from({length:rad},(_,x)=>typeTab[x][2]>=0);
 const choices=[];
 for(const A of [0,a,D,T])for(const B of [1,a,T,D])if(A!==B&&(B===1||M[B]))
  choices.push([A,B,(A===a)-(B===a),(A===T)-(B===T),pP[A],pM[B]]);
 function type(old,sa){
  if(old&&sa)return old>0?(sa>0?0:2):sa<0?1:3;
  if(old)return old>0?7:6;
  if(sa)return sa<0?4:5;
  return -1;
 }
 const L=1<<Lbits,ml=L-1,m0=new Uint32Array(L),m1=new Uint32Array(L),pop=new Uint8Array(1<<14);
 for(let i=1;i<pop.length;i++)pop[i]=pop[i>>1]+(i&1);
 const LF=UG===0?2:UG===1?8:48;
 assert(a===12&&base*rad*3*LF<2**25);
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
  let status=0,negBits=0;
  for(let j=0;j<W-1;j++){
   const vj=v[j],state=vj<2?vj:vj%2?3:2;
   if(j<W-2)status|=state<<(2*j);
   if(state===3)negBits|=1<<j;
  }
  const tail=v[W-2];if(old){assert(tail>=2);const mate=(tail-2)>>1;assert(mate<W-2&&((v[mate]-2)>>1)===W-2);}
  else assert.equal(tail,0);
  let rank=0,n=pop[negBits];
  for(let j=0;j<W-1;j++)if(v[j]>=2&&v[j]%2===0){
   const p=(v[j]-2)>>1,mask=1<<p;assert(negBits&mask);
   rank=rank*n+pop[negBits&(mask-1)];n--;negBits^=mask;
  }
  assert.equal(n,0);
  let loc;
  if(UG===0){assert(prev===0&&spent===0&&(pend===0||pend===5));loc=+(pend===5);}
  else if(UG===1){
   if(upFree[mask]){assert(spent===0&&(pend===0||pend===5));loc=2*prev+(pend===5);}
   else if(pend>0&&pend<5){assert(prev===0&&spent===0);loc=3+pend;}
   else {assert(prev===0&&(pend===0||pend===5));loc=2*spent+(pend===5);}
  }else loc=(prev*6+pend)*2+spent;
  const key=((c*rad+mask)*3+old+1)*LF+loc;
  assert(rank<8192);
  const z0=(status|((key&63)<<26))>>>0,z1=(((key>>>6)<<13)|rank)>>>0;
  let h=Math.imul(z0,0x165667b1)^Math.imul(z1,0x9e3779b1);
  h=Math.imul(h^(h>>>16),0x7feb352d);h=Math.imul(h^(h>>>15),0x846ca68b);
  let j=(h^(h>>>16))&ml;
  while(m1[j]){
   if(m0[j]===z0&&m1[j]===z1+1)return true;
   j=(j+1)&ml;
  }
  if(++stored>Math.floor(9*L/10)){abort=true;return true;}
  m0[j]=z0;m1[j]=z1+1;return false;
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
  const forced=jLo&&path.length>0&&c===first-pP[D],r=path.length;
  for(const [A,B,sa,st,pc,mc] of choices){
   if(forced&&(A!==0||(B===1?r>=jHi:r<jLo||B!==[0,a,T,D][eB])))continue;
   if(A!==0&&!P[A]||B!==1&&!M[B])continue;
   if(path.length===0&&(fp&&A!==[0,a,D,T][fp]||fn&&B!==[0,1,a,T,D][fn]))continue;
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
  if(!forced&&v[0]<2&&live){
   const t=type(old,0),nm=t<0?mask:typeTab[mask][t],ns=spent+resolve(pend,old,0);
   if(nm>=0&&ns<=C-5&&fwd(v.slice(),null,c,nm,0,t===7&&upFree[nm]?2:0,0,ns))return true;
  }
  return false;
 }
 const yes=go(Array(W).fill(0),first,0,0,0,0,0),ans={a,which,C,alpha,tau,UG,fp,fn,jLo,jHi,eB,yes,abort,visits,memo:stored};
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

const expected=[["A",6,0,0,0,0,0,0,0,0,10100690,7738141],["A",6,0,0,1,0,0,0,0,0,7609974,5896264],["A",6,1,0,0,0,0,0,0,0,3626177,2730745],["A",6,1,0,1,0,0,0,0,0,5875516,4442331],["T",6,0,1,0,0,0,0,0,0,5415506,4097813],["T",6,0,1,1,0,0,0,0,0,9729501,7496443],["T",6,0,2,0,0,0,0,0,0,3476369,2554533],["T",6,0,2,1,0,0,0,0,0,3088303,2345358],["D",5,0,1,0,1,0,0,0,0,1,1],["D",5,0,1,0,2,2,0,0,0,96419,73862],["D",5,0,1,0,2,3,0,0,0,3404689,2558359],["D",5,0,1,0,3,0,0,0,0,24940981,18333343],["D",5,0,1,0,2,1,1,5,1,11726627,8532273],["D",5,0,1,0,2,1,6,11,1,13522518,9895903],["D",5,0,1,0,2,1,1,5,2,29615426,21227123],["D",5,0,1,0,2,1,6,11,2,24429296,17739242],["D",5,0,1,0,2,1,1,5,3,11498283,8361225],["D",5,0,1,0,2,1,6,11,3,11216431,8316309]],out=[];
for(const [w,C,x,y,u,p,n,j,k,e,v,m] of expected){
 const r=run(12,w,C,x,y,u,p,n,m<10000000?24:25,46000000,j,k,e);
 assert(!r.yes&&!r.abort);assert.deepEqual([r.visits,r.memo],[v,m]);out.push(r);
 if(global.gc)global.gc();
}
console.log(JSON.stringify({gap:12,rows:out.length,allImpossible:true,maxVisits:Math.max(...out.map(x=>x.visits)),maxKeys:Math.max(...out.map(x=>x.memo)),totalVisits:out.reduce((v,x)=>v+x.visits,0)}));
