'use strict';
const assert=require('node:assert/strict');
function run(a,which,alpha,tau,uGoal,start=0,firstB=0,CAP=35000000){
 const D=a+1,T=a+2,W=a+3,m=6,N=m*D+7,P=Array(W).fill(0),M=P.slice(),pP=P.slice(),pM=P.slice();
 P[a]=M[a]=P[T]=M[T]=3; P[D]=m+(which==='D');M[D]=+(which==='D');P[1]=+(which==='1');M[0]=+(which==='0');
 let base=1,first=0;
 for(const t of [1,a,D,T])if(P[t]){pP[t]=base;first+=P[t]*base;base*=P[t]+1;}
 for(const t of [0,a,D,T])if(M[t]){pM[t]=base;first+=M[t]*base;base*=M[t]+1;}
 const targets=[3-tau-uGoal,2+alpha-uGoal,uGoal,uGoal+tau-alpha,1-alpha,alpha,1-tau,tau],places=[];
 let rad=1,final=0;
 for(const k of targets){assert(k>=0);places.push(rad);final+=k*rad;rad*=k+1;}
 const typeTab=Array.from({length:rad},(_,x)=>targets.map((k,i)=>Math.floor(x/places[i])%(k+1)===k?-1:x+places[i]));
 const upFree=Array.from({length:rad},(_,x)=>typeTab[x][2]>=0);
 const choices=[];
 for(const A of [0,1,a,D,T])for(const B of [0,1,a,D,T])if(A!==B&&(!A||P[A])&&(B===1||M[B]))
  choices.push({A,B,sa:(A===a)-(B===a),st:(A===T)-(B===T),pc:pP[A],mc:pM[B],ord:(which==='0'&&B===0)||(which==='1'&&A===1)});
 function type(old,sa){
  if(old&&sa)return old>0?(sa>0?0:2):sa<0?1:3;
  if(old)return old>0?7:6;
  if(sa)return sa<0?4:5;
  return -1;
 }
 const L=1<<25,ml=L-1,NW=Math.ceil((W-2)/6),keys=new Uint32Array(L),memory=Array.from({length:NW},()=>new Uint32Array(L));
 assert(W<=15&&((base*rad*3*8*4)*(T+1))<2**32);
 let visits=0,stored=0,abort=false;const path=[];
 const capM=m*D+P[1],capP=m*a+M[0],special=[];
 for(let c=0;c<base;c++){
  let bm=0,ps=0,ms=0;
  for(const t of [0,1,a,D,T]){
   const Pused=pP[t]?P[t]-Math.floor(c/pP[t])%(P[t]+1):0,Mused=pM[t]?M[t]-Math.floor(c/pM[t])%(M[t]+1):0;
   bm+=(Pused-Mused)*t;ps+=Pused;ms+=Mused;
  }
  special.push([bm,ms-ps]);
 }
 function duplicate(v,c,mask,old,prev,next,ord){
  const z=new Array(NW).fill(0);
  for(let j=0;j<W-2;j++)z[(j/6)|0]|=v[j]<<(5*(j%6));
  const b=v[W-2];if(old){assert(b>=2);const mate=(b-2)>>1;assert(mate<W-2&&((v[mate]-2)>>1)===W-2);}else assert.equal(b,0);
  const key=((((c*rad+mask)*3+old+1)*8+prev)*4+next)*(T+1)+ord+1;
  let h=Math.imul(key,0x165667b1);
  for(let j=0;j<NW;j++)h=Math.imul(h^z[j],0x9e3779b1);
  h=Math.imul(h^(h>>>16),0x7feb352d);h=Math.imul(h^(h>>>15),0x846ca68b);
  let j=(h^(h>>>16))&ml;
  loop:while(keys[j]){
   if(keys[j]===key){for(let k=0;k<NW;k++)if(memory[k][j]!==z[k]){j=(j+1)&ml;continue loop;}return true;}
   j=(j+1)&ml;
  }
  if(++stored>Math.floor(3*L/4)){abort=true;return true;}
  keys[j]=key;for(let k=0;k<NW;k++)memory[k][j]=z[k];return false;
 }
 function go(v,c,mask,old,prev,next,ord){
  if(++visits>CAP){abort=true;return false;}
  if(v[0]>=2&&v[0]%2===0&&!M[0])return false;
  let live=0,F=0;for(let j=0;j<W;j++)if(v[j]>=2){live++;F+=j*(v[j]%2?-1:1);}
  const [bm,dm]=special[c],n1=bm-F,p0=n1+dm;
  if(n1<0||p0<0||n1>capM||p0>capP)return false;
  if(duplicate(v,c,mask,old,prev,next,ord))return false;
  function fwd(w,L,cc,nm,zz,pr,nn,oo){
   if(w[0]>=2)return false;
   w.shift();for(let i=0;i<W-1;i++)if(w[i]>=2)w[i]-=2;w.push(0);
   path.push(L);if(go(w,cc,nm,zz,pr,nn,oo))return true;path.pop();return false;
  }
  for(const {A,B,sa,st,pc,mc,ord:isOrd} of choices){
   if((A!==0&&!P[A])||(B!==1&&!M[B]))continue;
   if(start&&path.length===0&&A!==[0,a,D,T][start])continue;
   if(firstB&&path.length===0&&B!==[0,1,a,D,T][firstB])continue;
   if(next===1&&sa!==-1||next===2&&sa!==0||ord===1&&!isOrd||ord>1&&isOrd)continue;
   const t=type(old,sa),nm=t<0?mask:typeTab[mask][t];if(nm<0)continue;
   let newOrd=Math.max(0,ord-1), newNext=0;
   if(t===2){
    // Ordinary anomaly is on exactly one arm. On RR it is the
    // previous -0 or the current +1; on CC its row lies ahead.
    if(which==='0'?(prev&4):isOrd){
     // Its complementary CC arm needs +T two rows before current,
     // or -a in the next row, in which case current +T/-T is absent.
     if(!(prev&2)){if(st||alpha!==0)continue;newNext=1;}
    }else{
     if(which==='0'?!M[0]:!P[1])continue; // the unused anomaly lies ahead
     newOrd=which==='0'?D:a-1;
     if(!(prev&1)){if(st!==1||tau!==1)continue;newNext=2;}
    }
   }
   const va=v[A],vb=v[B];
   if((va&&(va<2||va%2===0))||(vb&&(vb<2||vb%2===1)))continue;
   const x=va===0?-1:(va-3)>>1,y=vb===0?-1:(vb-2)>>1,cc=c-pc-mc;
   if(x===B){
    const ust=type(st,0),z=ust<0?nm:typeTab[nm][ust];
    if(cc===0&&live===2&&z===final&&!newOrd&&newNext!==1){path.push([A,B]);return true;}
    continue;
   }
   if(v[0]>=2&&A!==0&&B!==0)continue;
   const X=x<0?A:x,Y=y<0?B:y,w=v.slice();w[A]=w[B]=1;w[X]=2+2*Y;w[Y]=3+2*X;
   const newPrev=upFree[nm]?((t===4?1:0)|(t===7?2:0)|(which==='0'&&isOrd?4:0)):0;
   if(pc)P[A]--;if(mc)M[B]--;
   if(fwd(w,[A,B],cc,nm,st,newPrev,newNext,newOrd))return true;
   if(pc)P[A]++;if(mc)M[B]++;
   if(abort)return false;
  }
  if(next!==1&&ord!==1&&v[0]<2&&live){
   const t=type(old,0),nm=t<0?mask:typeTab[mask][t];
   if(nm>=0&&fwd(v.slice(),null,c,nm,0,t===7&&upFree[nm]?2:0,0,Math.max(0,ord-1)))return true;
  }
  return false;
 }
 const yes=go(Array(W).fill(0),first,0,0,0,0,0),ans={a,which,alpha,tau,uGoal,start,firstB,yes,abort,visits,memo:stored};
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

const expected=[[1,0,1,1],[2,1,26085811,18063902],[2,2,44681,33095],[2,4,1886990,1396578],[3,0,12413250,8944467]],out=[];
for(const [A,B,x,y] of expected){
 const r=run(11,'D',0,1,0,A,B);assert(!r.yes&&!r.abort);
 assert.deepEqual([r.visits,r.memo],[x,y]);out.push(r);
 if(global.gc)global.gc();
}
console.log(JSON.stringify({rows:out.length,allImpossible:true,maxVisits:Math.max(...out.map(x=>x.visits)),maxKeys:Math.max(...out.map(x=>x.memo))}));
