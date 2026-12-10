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
