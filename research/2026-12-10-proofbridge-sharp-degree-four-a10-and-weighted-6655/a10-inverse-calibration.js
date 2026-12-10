'use strict';
const assert=require('node:assert/strict');
// Outgoing arcs are streamed, not materialized.
const a=+(process.env.A||10),W=a+3,S=[0,1,a,a+1,a+2];
assert(W<=13&&W>=10);
const cfg={7:[39,47,51,5,7,200000,19],8:[423,499,538,48,67,900000,21],9:[137,159,170,14,19,4500000,23],10:[518,593,631,48,65,27000000,25]}[a];
const [QA,QD,QT,den,wantHT,CAP,HBITS]=cfg;
const q=new Int32Array(16);q[a]=QA;q[a+1]=QD;q[a+2]=QT;
const lo=new Uint32Array(CAP),hi=new Uint32Array(CAP),H=new Int32Array(CAP);
const hold=new Uint32Array(2**HBITS),HM=hold.length-1;
const queue=new Uint32Array(CAP+1),active=new Uint8Array(CAP);
const prev=new Int32Array(CAP).fill(-1),prLab=new Uint8Array(CAP); // optional positive-cycle witness
const wgt=new Int32Array(256),f=new Uint8Array(256),t=new Uint8Array(256);
for(const A of S)for(const B of S)if(A!==B){const L=1+A*W+B;f[L]=A;t[L]=B;wgt[L]=q[A]-q[B]-den;}
const IDLE=-1000000000,TL=0xffffffff;
let inspect=null;
let n=0,head=0,tail=1,pops=0,verify=false,arcs=0,term=-1;
function get(l,h){
 let j=(Math.imul(l,0x9e3779b1)^Math.imul(h,0x85ebca77))|0;
 j=Math.imul(j^(j>>>16),0x7feb352d);j=Math.imul(j^(j>>>15),0x846ca68b);j=(j^(j>>>16))&HM;
 while(hold[j]){
  const v=hold[j]-1;
  if(lo[v]===l&&hi[v]===h)return v;
  j=(j+1)&HM;
 }
 if(verify||n>=CAP)throw Error('state capacity or missing state '+[n,l,h]);
 const v=n++;hold[j]=v+1;lo[v]=l;hi[v]=h;H[v]=IDLE;
 if(l===TL){assert(h===0&&term<0);term=v;}
 return v;
}
assert.equal(get(0,0),0);H[0]=0;active[0]=1;
const V=new Uint8Array(13),sa=new Uint8Array(13),sm=new Uint32Array(13);
for(let i=1;i<W;i++){sa[i]=(5*(i-1))%30;sm[i]=31<<sa[i];}
function stream(u){
 let l=lo[u],h=hi[u];if(l===TL)return;
 let shiftLo=0,shiftHi=0,numOpen=0;
 for(let i=0;i<W;i++){
  const z=i<6?(l>>(5*i))&31:i<12?(h>>(5*(i-6)))&31:0;
  V[i]=z;numOpen+=(z>=2);
  if(i>0){const y=z<2?z:z-2;if(i<=6)shiftLo|=(y<<sa[i]);else shiftHi|=(y<<sa[i]);}
 }
 const hu=H[u];
 function edge(A,B,l,h,L){
  const v=get(l,h);
  if(inspect){inspect(u,v,L);return;}
  if(verify){if(H[v]<hu+wgt[L])throw Error('bad potential '+[u,v,L]);arcs++;return;}
  const x=hu+wgt[L];
  if(H[v]<x){
   H[v]=x;prev[v]=u;prLab[v]=L;
   if(!active[v]){active[v]=1;queue[tail++]=v;if(tail===queue.length)tail=0;assert(tail!==head);}
  }
 }
 if(V[0]<2)edge(0,0,shiftLo,shiftHi,0);
 for(const A of S){
  const va=V[A];if(va!==0&&!(va>=2&&(va&1)))continue;
  const x=va===0?-1:(va-3)>>1;
  for(const B of S){
   const vb=V[B];if(A===B||(vb!==0&&!(vb>=2&&!(vb&1))))continue;
   const L=1+A*W+B;
   if(x===B){if(numOpen===2)edge(A,B,TL,0,L);continue;}
   const y=vb===0?-1:(vb-2)>>1, X=x>=0?x:A, Y=y>=0?y:B;
   if(X===0||Y===0||(V[0]>=2&&A!==0&&B!==0))continue;
   let l=shiftLo,h=shiftHi;
   if(A>0){if(A<=6)l=(l&~sm[A])|(1<<sa[A]);else h=(h&~sm[A])|(1<<sa[A]);}
   if(B>0){if(B<=6)l=(l&~sm[B])|(1<<sa[B]);else h=(h&~sm[B])|(1<<sa[B]);}
   if(X<=6)l=(l&~sm[X])|((2*Y)<<sa[X]);else h=(h&~sm[X])|((2*Y)<<sa[X]);
   if(Y<=6)l=(l&~sm[Y])|((1+2*X)<<sa[Y]);else h=(h&~sm[Y])|((1+2*X)<<sa[Y]);
   edge(A,B,l,h,L);
  }
 }
}
function searchCycle(){
 const seen=new Uint8Array(n);
 for(let u=0;u<n;u++){
  let v=u;while(!seen[v]&&prev[v]>=0){seen[v]=1;v=prev[v];}
  if(seen[v]===1){
   const C=[];let sum=0;const root=v;
   do{C.push(prLab[v]);sum+=wgt[prLab[v]];v=prev[v];}while(v!==root);
   if(sum>0){
    const p=new Int32Array(W);let cost=0;
    for(const L of C)if(L){p[f[L]]++;p[t[L]]--;cost++;}
    return {root,word:C.reverse(),weight:sum,proj:[p[a],p[a+1],p[a+2]],cost,packed:[lo[root],hi[root]]};
   }
  }
  v=u;while(seen[v]===1){seen[v]=2;v=prev[v];}
 }
 return null;
}
const begun=Date.now();
while(head!==tail){
 const u=queue[head++];if(head===queue.length)head=0;active[u]=0;stream(u);
 if(++pops%5000000===0){
  console.log(JSON.stringify({progress:true,a,pops,n,ht:H[term],seconds:(Date.now()-begun)/1000,rss:process.memoryUsage().rss}));
  if(a>=10){const witness=searchCycle();if(witness){console.log(JSON.stringify({countercycle:witness}));process.exit(3);}}
  if(pops>=220000000)throw Error('bounded run cap (no inference)');
 }
}
assert.equal(H[0],0);assert.equal(H[term],wantHT);
verify=true;
for(let u=0;u<n;u++)stream(u);
console.log(JSON.stringify({done:true,a,n,arcs,pops,ht:H[term],term,rss:process.memoryUsage().rss,seconds:(Date.now()-begun)/1000}));

const WANT_CAP=+(process.env.SLACK||75);
function getOld(l,h){
 let j=(Math.imul(l,0x9e3779b1)^Math.imul(h,0x85ebca77))|0;
 j=Math.imul(j^(j>>>16),0x7feb352d);j=Math.imul(j^(j>>>15),0x846ca68b);j=(j^(j>>>16))&HM;
 while(hold[j]){
  const v=hold[j]-1;if(lo[v]===l&&hi[v]===h)return v;j=(j+1)&HM;
 }
 return -1;
}
const V0=new Uint8Array(W),V1=new Uint8Array(W);
function prior(U,send){
 const l=lo[U],h=hi[U],hu=H[U];
 function emit(V,L){
  if(V[W-1]!==0)return;
  let l=0,h=0;
  for(let i=0;i<6;i++)l|=V[i]<<(5*i);
  for(let i=6;i<W-1;i++)h|=V[i]<<(5*(i-6));
  const u=getOld(l,h);
  if(u>=0){
   const sl=hu-H[u]-wgt[L];assert(sl>=0);
   send(u,L,sl);
  }
 }
 if(l===TL){
  const slots=[];
  for(const A of S)for(const B of S)if(A!==B&&A<W-1&&B<W-1){
   const L=1+A*W+B;slots.length=0;V1.fill(0);
   for(let i=0;i<W-1;i++)if(i!==A&&i!==B)slots.push(i);
   V1[A]=3+2*B;V1[B]=2+2*A;
   for(let k=0;k<2**slots.length;k++){
    for(let i=0;i<slots.length;i++)V1[slots[i]]=(k>>i)&1;
    emit(V1,L);
   }
  }
  return;
 }
 for(let i=1;i<W;i++){
  const j=i-1,z=j<6?(l>>>(5*j))&31:(h>>>(5*(j-6)))&31;
  V0[i]=z>=2?z+2:z;
 }
 for(let c=0;c<2;c++){
  V0[0]=c;emit(V0,0);
  for(const A of S){
   const va=V0[A];if(va!==1&&!(va>=2&&!(va&1)))continue;
   for(const B of S){
    const vb=V0[B];if(A===B||(vb!==1&&!(vb>=2&&(vb&1))))continue;
    const L=1+A*W+B;
    for(let X=1;X<W;X++){
     const vx=V0[X];if(vx<2||(vx&1)||(va!==1&&X!==A))continue;
     const Y=(vx-2)>>1;if(vb!==1&&Y!==B)continue;
     V1.set(V0);
     if(va===1){V1[A]=3+2*X;V1[X]=2+2*A;}else V1[A]=0;
     if(vb===1){V1[B]=2+2*Y;V1[Y]=3+2*B;}else V1[B]=0;
     emit(V1,L);
    }
   }
  }
 }
}
const parity=new Uint8Array(256);
for(let L=1;L<256;L++)parity[L]=((f[L]===a)-(t[L]===a)+(f[L]===a+2)-(t[L]===a+2))&1;
function compact(O,cap){
 const ds=new Map([[O,0]]), layers=Array.from({length:cap+1},()=>[]);
 layers[0].push(O);
 for(let s=0;s<=cap;s++)for(let j=0;j<layers[s].length;j++){
  const u=layers[s][j];if(ds.get(u)!==s)continue;
  prior(u,(v,L,w)=>{
   const d=s+w;
   if(d>cap||(ds.get(v)??255)<=d)return;
   ds.set(v,d);layers[d].push(v);
  });
  if(ds.size>130000)throw Error('reverse compact cap '+[a,O,cap,ds.size]);
 }
 const pos=new Map(),ids=[];
 for(const u of ds.keys()){pos.set(u,ids.length);ids.push(u);}
 const off=2*(cap+1),NN=off*ids.length;
 if(NN>20000000)throw Error('layer allocation cap');
 const pred=new Int32Array(NN).fill(-1),lab2=new Uint8Array(NN),q=Array.from({length:cap+1},()=>[]);
 const K=off*pos.get(O);pred[K]=K;q[0].push(K);
 let visits=0;
 for(let s=0;s<=cap;s++)for(let j=0;j<q[s].length;j++){
  const key=q[s][j],u=ids[Math.floor(key/off)],b=key&1;visits++;
  prior(u,(v,L,w)=>{
   const d=s+w;if(d>cap)return;
   const P=pos.get(v);assert(P!==undefined);
   const v0=P*off+2*d+(b^parity[L]);
   if(pred[v0]>=0)return;
   pred[v0]=key;lab2[v0]=L;q[d].push(v0);
  });
 }
 function find(u,s,b){const i=pos.get(u);if(i===undefined||s>cap)return null;
  let k=i*off+2*s+b;if(pred[k]<0)return null;
  const p=[];while(pred[k]!==k){p.push(lab2[k]);k=pred[k];}return p;}
 return {find,ds,visits,vertices:ids.length};
}
function histogram(word){
 const p=Array(W).fill(0);let cost=0;
 for(const L of word)if(L){p[f[L]]++;p[t[L]]--;cost++;}
 return {p,cost};
}

const chk=new Set();
inspect=(u,v,L)=>{const x=(u*n+v)*256+L;assert(Number.isSafeInteger(x));assert(!chk.has(x));chk.add(x);};
for(let u=0;u<n;u++)stream(u);
assert.equal(chk.size,arcs);
for(let u=0;u<n;u++)prior(u,(v,L,s)=>{assert(chk.delete((v*n+u)*256+L));});
assert.equal(chk.size,0);
console.log('FULL REVERSE MATCH',n,arcs);
