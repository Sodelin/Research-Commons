'use strict';
// Standalone exact certificate. Node.js, no external packages, files, or solver. The graph and every accepted slack are regenerated.
const assert=require('node:assert/strict');
function sweep(a){
 const W=a+3, S=[0,1,a,a+1,a+2],NMAX=1000000,EMAX=4700000;
 const states=new Float64Array(NMAX),start=new Int32Array(NMAX+1),to=new Int32Array(EMAX), lab=new Uint8Array(EMAX);
 const p=Array.from({length:W},(_,i)=>2**(5*i)),v=Array(W).fill(0),ids=new Map([[0,0]]);
 const idx=(x)=>{const id=ids.get(x);if(id!==undefined)return id;if(n>=NMAX)throw Error('state cap');states[n]=x;ids.set(x,n);return n++;};
 let n=1,k=0;
 function edge(x,L){if(k>=EMAX)throw Error('edge cap');to[k]=idx(x);lab[k++]=L;}
 function advance(){
  if(v[0]>=2)return -2;
  let z=0;for(let i=1;i<W;i++)z+=p[i-1]*(v[i]<2?v[i]:v[i]-2);
  return z;
 }
 for(let u=0;u<n;u++){
  start[u]=k;let z=states[u];if(z===-1)continue;
  let extra=0;
  for(let i=0;i<W;i++){v[i]=z%32;z=Math.floor(z/32);if(v[i]>=2)extra++;}
  const sk=advance();if(sk>=0)edge(sk,0);
  for(const A of S){
   const va=v[A];if(va!==0&&!(va>=2&&va%2===1))continue;
   const x=va===0?-1:(va-3)/2;
   for(const B of S){
    const vb=v[B];
    if(A===B||(vb!==0&&!(vb>=2&&vb%2===0)))continue;
    if(x===B){if(extra===2)edge(-1,A*W+B+1);continue;}
    const y=vb===0?-1:(vb-2)/2,X=x<0?A:x,Y=y<0?B:y,vX=v[X],vY=v[Y];
    v[A]=v[B]=1;v[X]=2+2*Y;v[Y]=3+2*X;
    const q=advance();
    v[X]=vX;v[Y]=vY;v[A]=va;v[B]=vb;
    if(q>=0)edge(q,A*W+B+1);
   }
  }
 }
 start[n]=k;return {start,to,lab,n,k,term:ids.get(-1),a,W,S,states};
}
function label(a,b,W){return a*W+b+1;}
function offsets(t,W){return t===0?[-1,-1]:[Math.floor((t-1)/W),(t-1)%W];}

const g=sweep(8),{a,W,S,start,to,lab,n,k,term}=g;
const f=new Uint8Array(256),t=new Uint8Array(256);for(const i of S)for(const j of S){const l=label(i,j,W);f[l]=i;t[l]=j;}
function weight(Q,den){
 const q=Array(W).fill(0),ws=new Float64Array(256);for(let j=0;j<3;j++)q[a+j]=Q[j];
 for(const i of S)for(const j of S)if(i!==j)ws[label(i,j,W)]=q[i]-q[j]-den;
 return ws;
}

function potential(Q,den) {
 const ws=weight(Q,den),h=new Float64Array(n).fill(-1e9),inq=new Uint8Array(n),queue=new Int32Array(n+1);
 let l=0,r=1,pops=0;h[0]=0;inq[0]=1;
 while(l!==r){
  if(++pops>8000000)throw Error('potential work cap');
  const u=queue[l];l=(l+1)%queue.length;inq[u]=0;
  for(let e=start[u];e<start[u+1];e++){
   const v=to[e],v0=h[u]+ws[lab[e]];
   if(h[v]<v0){assert(Number.isSafeInteger(v0));h[v]=v0;if(!inq[v]){inq[v]=1;queue[r]=v;r=(r+1)%queue.length;}}
  }
 }
 for(let u=0;u<n;u++){
  assert(h[u]>-1e9);
  for(let e=start[u];e<start[u+1];e++)assert(h[to[e]]>=h[u]+ws[lab[e]]);
 }
 return {h,ws};
}

const Q=[423,499,538],den=48,PP=48,lim=61;
const {h,ws}=potential(Q,den);
assert.deepEqual([n,k,term,h[0],h[term]],[749506,2754285,17,0,67]);
const low=new Uint8Array(k),eU=new Int32Array(k),rcnt=new Int32Array(n+1);
for(let u=0;u<n;u++)for(let e=start[u];e<start[u+1];e++){
 eU[e]=u;low[e]=Math.min(lim+1,h[to[e]]-h[u]-ws[lab[e]]);
 if(low[e]<=lim&&u!==to[e])rcnt[to[e]+1]++;
}
for(let j=1;j<=n;j++)rcnt[j]+=rcnt[j-1];
const rpos=Int32Array.from(rcnt), rev=new Int32Array(rcnt[n]);
for(let e=0;e<k;e++)if(low[e]<=lim&&(lab[e]!==0||eU[e]!==to[e]))rev[rpos[to[e]]++]=e;
function raw(reverse){
 const ds=new Uint8Array(n).fill(255),layers=Array.from({length:lim+1},()=>[]),s=reverse?term:0;ds[s]=0;layers[0].push(s);
 for(let i=0;i<=lim;i++)for(let j=0;j<layers[i].length;j++){
  const u=layers[i][j];if(ds[u]!==i)continue;
  for(let e0=(reverse?rcnt[u]:start[u]),en=(reverse?rcnt[u+1]:start[u+1]);e0<en;e0++){
   const e=reverse?rev[e0]:e0,v=reverse?eU[e]:to[e],d=i+low[e];
   if(d>lim||d>=ds[v])continue;ds[v]=d;layers[d].push(v);
  }
 }
 return ds;
}
const ff=raw(false),bb=raw(true),packed=new Int32Array(n).fill(-1),us=[];
for(let u=0;u<n;u++)if(ff[u]+bb[u]<=lim){packed[u]=us.length;us.push(u);}

const len=lim+1, NN=len*us.length;
if(NN>7000000)throw Error('slack graph cap');
function exactLayers(reverse){
 const pred=new Int32Array(NN).fill(-1),la=new Uint8Array(NN),layers=Array.from({length:lim+1},()=>[]);
 let visits=0;
 const s=reverse?term:0,init=packed[s]*len;pred[init]=init;layers[0].push(init);
 for(let i=0;i<=lim;i++)for(let j=0;j<layers[i].length;j++){
  const p=layers[i][j],u=us[Math.floor(p/len)];visits++;
  for(let e0=(reverse?rcnt[u]:start[u]),en=(reverse?rcnt[u+1]:start[u+1]);e0<en;e0++){
   const e=reverse?rev[e0]:e0,v=reverse?eU[e]:to[e],d=i+low[e];
   if(packed[v]<0||d+(reverse?ff:bb)[v]>lim)continue;
   const q=packed[v]*len+d;
   if(pred[q]>=0)continue;pred[q]=p;la[q]=lab[e];layers[d].push(q);
  }
 }
 function got(u,t){return pred[packed[u]*len+t]>=0;}
 function path(u,t){
  let i=packed[u]*len+t;const p=[];assert(pred[i]>=0);
  while(pred[i]!==i){p.push(la[i]);i=pred[i];}
  if(!reverse)p.reverse();return p;
 }
 return {got,path,visits};
}
function hist(w){const x=Array(W).fill(0);let N=0;for(const e of w)if(e){x[f[e]]++;x[t[e]]--;N++;}return {x,N};}

const sigma=[19,0,29,10,39,20,49,30,59,40,21,50,31,12,41,22,51,32,61,42,23,52,33,14,43,24,53,34,15,44,25,6,35,16,45,26,55,36,17,46,27,8,37,18,47,28,9,38];
const [U,V,Z]=[[2,2,2,2,2,9,101,101,2,2,2,2,11,9,101,101,101,2,2,2,11,9,2,101,101,101,2,2,11,9,2,2,101,101,101,2,11,9,2,2,2,101,101,101,11,9,2,2,2,2,101,101,0,9,2,2,2,2,2,101,0],[2,2,2,2,2,9,112,90,2,2,2,2,9,2,2,112,90,2,9,0,2,2,2,2,101,0],[2,2,2,2,2,11,90,0,0,0,0,0,0,101,0]];
function follows(u,w,requireTight=false){
 for(const L of w){
  let got=-1;
  for(let e=start[u];e<start[u+1];e++)if(lab[e]===L){got=e;break;}
  assert(got>=0);
  if(requireTight)assert.equal(low[got],0);
  u=to[got];
 }
 return u;
}
for(const [w,triple,N] of [[U,[-7,17,-5],59],[V,[-1,1,2],24],[Z,[1,1,-1],8]]){
 assert.equal(follows(4,w,true),4);const x=hist(w);assert.equal(x.N,N);assert.deepEqual(x.x.slice(a),triple);
}
const repeat=(w,k)=>{assert(Number.isInteger(k)&&k>=0);return Array.from({length:k},()=>w).flat();};
const pump=[...U,...repeat(V,12),...repeat(Z,19)];
const ph=hist(pump);
assert.equal(follows(4,pump,true),4);assert.equal(ph.N,499);
assert.deepEqual(S.map(i=>ph.x[i]),[384,-432,0,48,0]);
function literal(word,m,N){
 const plus=new Map(),minus=new Map(),P=Array(W).fill(0);
 word.forEach((L,r)=>{if(L){
  const [A,B]=offsets(L,W);assert(S.includes(A)&&S.includes(B)&&A!==B);
  assert(!plus.has(r+A)&&!minus.has(r+B));plus.set(r+A,r);minus.set(r+B,r);
  P[A]++;P[B]--;
 }});
 assert.equal(plus.size,N);assert.equal(minus.size,N);for(const c of plus.keys())assert(minus.has(c));
 const f=new Map([...plus].map(([c,r])=>[r,minus.get(c)])),s=f.keys().next().value,hit=new Set();
 let r=s;while(!hit.has(r)){assert(f.has(r));hit.add(r);r=f.get(r);}
 assert.equal(r,s);assert.equal(hit.size,N);
 assert.deepEqual(S.map(i=>P[i]),[8*m,-9*m,0,m,0]);
}
const F=exactLayers(false),B=exactLayers(true);
const all=[];for(let j=0;j<=lim;j++)if(F.got(term,j))all.push(j);
assert.deepEqual(Array.from({length:lim+1},(_,j)=>j).filter(j=>!all.includes(j)),[1,2,3,4,5,7,11,13]);
assert.deepEqual([us.length,F.visits,B.visits],[7523,98819,97456]);
assert.deepEqual(sigma.map((s,r)=>s>=48?r:-1).filter(r=>r>=0),[6,8,11,16,18,21,26,36]);
const lengths=[];let physical=0;
for(let m=1;m<=PP;m++){
 const min=all.find(t=>(499*m-67+t)%48===0),N=(499*m-67+min)/48;
 assert.equal(min,sigma[m%PP]);assert(Number.isInteger(N));
 let seed=null;
 for(let i=0;i<=min;i++){
  if(!F.got(4,i)||!B.got(4,min-i))continue;
  const pre=F.path(4,i),post=B.path(4,min-i),{x}=hist([...pre,...post]),[A,D,T]=x.slice(a);
  const p=(m-D+3*A+2*T)/48,y=12*p-A-T,z=19*p-2*A-T;
  if(![p,y,z].every(v=>Number.isInteger(v)&&v>=0))continue;
  seed={pre,post,fill:[...repeat(U,p),...repeat(V,y),...repeat(Z,z)]};
  break;
 }
 assert(seed,'missing first positive seed at '+m);
 const {pre,post,fill}=seed;
 assert.equal(follows(0,pre),4);assert.equal(follows(4,fill,true),4);assert.equal(follows(4,post),term);
 for(let j=0;j<3;j++){literal([...pre,...fill,...repeat(pump,j),...post],m+48*j,N+499*j);physical++;}
 lengths.push(N);
}
console.log(JSON.stringify({states:n,edges:k,hT:h[term],slackCap:lim,core:us.length,forward:F.visits,backward:B.visits,
 attainableSlack:all,correction:sigma,firstPositiveLengths:lengths,literalWitnesses:physical,leastDriftPeriod:48,drift:499}));
