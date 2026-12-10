'use strict';
const assert=require('node:assert/strict');
// Outgoing arcs are streamed, not materialized.
const a=10,W=a+3,S=[0,1,a,a+1,a+2];
assert(W<=13&&W>=10);
const cfg=[518,593,631,48,65,27000000,25];
const [QA,QD,QT,den,wantHT,CAP,HBITS]=cfg;
const q=new Int32Array(16);q[a]=QA;q[a+1]=QD;q[a+2]=QT;
const lo=new Uint32Array(CAP),hi=new Uint32Array(CAP),H=new Int32Array(CAP);
const hold=new Uint32Array(2**HBITS),HM=hold.length-1;
let queue=new Uint32Array(CAP+1),active=new Uint8Array(CAP);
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
  if(x<=IDLE||x>=2147483648)throw Error('integer potential range exceeded');
  if(H[v]<x){
   H[v]=x;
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
const begun=Date.now();
while(head!==tail){
 const u=queue[head++];if(head===queue.length)head=0;active[u]=0;stream(u);
 if(++pops%25000000===0){
  console.log(JSON.stringify({progress:true,a,pops,n,ht:H[term],seconds:(Date.now()-begun)/1000,rss:process.memoryUsage().rss}));
  
  if(pops>=220000000)throw Error('bounded run cap (no inference)');
 }
}
assert.equal(H[0],0);assert.equal(H[term],wantHT);
assert.equal(n,25432642);
if(process.env.CHECK_EDGES==='1'){
 verify=true;
 for(let u=0;u<n;u++)stream(u);
 assert.equal(arcs,91386669);
}
assert.deepEqual([lo[4],hi[4]],[21,65536]);
queue=null;active=null;if(global.gc)global.gc();
console.log(JSON.stringify({phase:'potential',states:n,edgeCheck:arcs||'worklist fixed point',updates:pops,hT:H[term],seconds:(Date.now()-begun)/1000}));

const WANT_CAP=72;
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
// A and T are the signed coordinates at a and a+2. Reversal preserves their sum modulo 2.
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
  if(ds.size>200000)throw Error('reverse compact cap '+[a,O,cap,ds.size]);
 }
 const pos=new Map(),ids=[];
 for(const u of ds.keys()){pos.set(u,ids.length);ids.push(u);}
 const off=2*(cap+1),NN=off*ids.length;
 if(NN>30000000)throw Error('layer allocation cap');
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


const {U,V:VV,Z}=words(a),pump=[...U,...copy(VV,8),...copy(Z,17)];
assert.deepEqual(counts(pump,a),{p:[480,-528,0,48,0],N:593});
columnGraph(pump,a,true);
for(const [word,expected,N] of [[U,[-9,23,-7],95],[VV,[-1,1,3],41],[Z,[1,1,-1],10]]){
 const h=counts(word,a);assert.deepEqual(h.p.slice(2),expected);assert.equal(h.N,N);columnGraph(word,a,true);
 assert.equal(518*h.p[2]+593*h.p[3]+631*h.p[4],48*N);
}
const B=compact(term,WANT_CAP),F=compact(4,WANT_CAP-(B.ds.get(4)??0));
const expected=[0,31,14,45,28,59,42,25,56,39,22,53,36,67,50,33,16,47,30,61,44,27,10,41,24,55,38,21,52,35,18,49,32,15,46,29,12,43,26,57,40,23,6,37,20,51,34,17],sigma=[],residues=[],lengths=[];
const decode=(w)=>w.map(L=>L?[f[L],t[L]]:null);
let checks=0;
for(let m=1;m<=48;m++){
 let sl=0;
 while(sl<=WANT_CAP&&((593*m-65+sl)%48!==0||!B.find(0,sl,0)))sl++;
 assert.equal(sl,expected[m-1]);sigma.push(sl);
 const N=(593*m-65+sl)/48;lengths.push(N);
 if(N>Math.ceil((593*m-65)/48))residues.push(m%48);
 let seed=null;
 for(let j=0;j<=sl&&!seed;j++)for(let b=0;b<2;b++){
  const pre=F.find(0,j,b),post=B.find(4,sl-j,b);
  if(!pre||!post)continue;
  const {p}=histogram([...pre,...post]),[A,D,T]=p.slice(a);
  const x=(m-D+2*A+T)/48,y=8*x-(A+T)/2,z=17*x-(3*A+T)/2;
  if(![x,y,z].every(c=>Number.isInteger(c)&&c>=0))continue;
  seed={pre:decode(pre),post:decode(post),fill:[...copy(U,x),...copy(VV,y),...copy(Z,z)]};break;
 }
 assert(seed,'missing repair for '+m);const {pre,post,fill}=seed;
 for(let k=0;k<3;k++){
  const n=m+48*k,word=[...pre,...fill,...copy(pump,k),...post];
  assert.deepEqual(counts(word,a),{p:[10*n,-11*n,0,n,0],N:N+593*k});
  columnGraph(word,a,false);checks++;
 }
}
assert.deepEqual(residues,[6,9,12,14,15,20,26,29,32,40,46]);
assert.deepEqual([B.vertices,F.vertices,B.visits,F.visits,checks],[44884,44738,1054589,1054425,144]);
console.log(JSON.stringify({phase:'done',sigmaFirstM1Through48:sigma,defectResidues:residues,firstPositiveLengths:lengths,
 boundedSlack:WANT_CAP,suffixCore:B.vertices,prefixCore:F.vertices,suffixVisits:B.visits,prefixVisits:F.visits,
 literalWitnesses:checks,driftStep:48,rowDrift:593,elapsedSeconds:(Date.now()-begun)/1000}));
