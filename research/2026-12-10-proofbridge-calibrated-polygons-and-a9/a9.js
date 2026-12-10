'use strict';
// Standalone exact replay; no external packages, files, solvers, or network.
const assert=require('node:assert/strict');
function sweep(a){
 const W=a+3, S=[0,1,a,a+1,a+2],NMAX=5000000,EMAX=22000000;
 const states=new Float64Array(NMAX),high=new Uint8Array(NMAX),start=new Int32Array(NMAX+1),to=new Int32Array(EMAX), lab=new Uint8Array(EMAX);
 const p=Array.from({length:W},(_,i)=>2**(5*i)),v=Array(W).fill(0),ids=Array.from({length:32},()=>new Map());ids[0].set(0,0);
 let h0=0;
 const idx=(x,H)=>{const id=ids[H].get(x);if(id!==undefined)return id;if(n>=NMAX)throw Error('state cap');states[n]=x;high[n]=H;ids[H].set(x,n);return n++;};
 let n=1,k=0;
 function edge(x,L){if(k>=EMAX)throw Error('edge cap');to[k]=idx(x,x<0?0:h0);lab[k++]=L;}
 function advance(){
  if(v[0]>=2)return -2;
  let z=0;for(let i=1;i<Math.min(W,11);i++)z+=p[i-1]*(v[i]<2?v[i]:v[i]-2);
  h0=W<12?0:(v[11]<2?v[11]:v[11]-2);return z;
 }
 for(let u=0;u<n;u++){
  start[u]=k;let z=states[u];if(z===-1)continue;
  let extra=0;
  for(let i=0;i<W;i++){v[i]=i===10?high[u]:z%32;z=Math.floor(z/32);if(v[i]>=2)extra++;}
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
 start[n]=k;return {start,to,lab,n,k,term:ids[0].get(-1),a,W,S};
}
function label(a,b,W){return a*W+b+1;}
function offsets(t,W){return t===0?[-1,-1]:[Math.floor((t-1)/W),(t-1)%W];}

const g=sweep(9),{a,W,S,start,to,lab,n,k,term}=g;
if(global.gc)global.gc();
assert.deepEqual([n,k,term],[4300002,15606669,17]);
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
  if(++pops>30000000)throw Error('potential work cap');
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


const Q=[137,159,170],den=14,PP=42,lim=21;
const {h,ws}=potential(Q,den);
if(global.gc)global.gc();
assert.equal(h[term],19);assert.equal(h[0],0);

const low=new Uint8Array(k),rp=new Int32Array(n+1);
for(let u=0;u<n;u++)for(let e=start[u];e<start[u+1];e++){
 low[e]=Math.min(lim+1,h[to[e]]-h[u]-ws[lab[e]]);
 if(low[e]<=lim&&(lab[e]!==0||u!==to[e]))rp[to[e]+1]++;
}
for(let j=1;j<=n;j++)rp[j]+=rp[j-1];
let pos=Int32Array.from(rp);const ru=new Int32Array(rp[n]), rs=new Uint8Array(rp[n]), rl=new Uint8Array(rp[n]);
for(let u=0;u<n;u++)for(let e=start[u];e<start[u+1];e++){
 if(low[e]>lim||(lab[e]===0&&u===to[e]))continue;
 const j=pos[to[e]]++; ru[j]=u;rs[j]=low[e];rl[j]=lab[e];
}
pos=null;
if(global.gc)global.gc();
const dr=new Int8Array(256),db=new Uint8Array(256);
for(let z=1;z<256;z++){
 const A=(f[z]===a)-(t[z]===a),D=(f[z]===a+1)-(t[z]===a+1),T=(f[z]===a+2)-(t[z]===a+2);
 dr[z]=D-2*A-T;db[z]=(A+T)&1;
}
function raw(reverse){
 const ds=new Uint8Array(n).fill(255),layers=Array.from({length:lim+1},()=>[]),s=reverse?term:0;ds[s]=0;layers[0].push(s);
 for(let i=0;i<=lim;i++)for(let j=0;j<layers[i].length;j++){
  const u=layers[i][j];if(ds[u]!==i)continue;
  for(let e0=(reverse?rp[u]:start[u]),en=(reverse?rp[u+1]:start[u+1]);e0<en;e0++){
   const v=reverse?ru[e0]:to[e0],d=i+(reverse?rs[e0]:low[e0]);
   if(d>lim||d>=ds[v])continue;ds[v]=d;layers[d].push(v);
  }
 }
 return ds;
}
const ff=raw(false),bb=raw(true),packed=new Int32Array(n).fill(-1),us=[];
for(let u=0;u<n;u++)if(ff[u]+bb[u]<=lim){packed[u]=us.length;us.push(u);}

const RR=2*PP,NN=RR*us.length;
assert(packed[0]>=0&&packed[4]>=0&&packed[term]>=0);
if(NN>16000000)throw Error('residue graph cap');
function modular(reverse){
 const ds=new Uint8Array(NN).fill(255),pred=new Int32Array(NN).fill(-1),la=new Uint8Array(NN),layers=Array.from({length:lim+1},()=>[]);
 let visits=0;
 const s=reverse?term:0,init=packed[s]*RR;ds[init]=0;layers[0].push(init);
 for(let i=0;i<=lim;i++)for(let j=0;j<layers[i].length;j++){
  const p=layers[i][j];if(ds[p]!==i)continue;visits++;
  const u=us[Math.floor(p/RR)],r=(p%RR)>>1,b=p&1;
  for(let e0=(reverse?rp[u]:start[u]),en=(reverse?rp[u+1]:start[u+1]);e0<en;e0++){
   const v=reverse?ru[e0]:to[e0],d=i+(reverse?rs[e0]:low[e0]),L=(reverse?rl[e0]:lab[e0]);
   if(packed[v]<0||d+(reverse?ff:bb)[v]>lim)continue;
   const t=dr[L],q=packed[v]*RR+2*((r+(reverse?-t:t)+PP)%PP)+(b^db[L]);
   if(d>=ds[q])continue;ds[q]=d;pred[q]=p;la[q]=L;layers[d].push(q);
  }
 }
 function get(u,r,b){return ds[packed[u]*RR+2*r+b];}
 function path(u,r,b){
  let i=packed[u]*RR+2*r+b,p=[];
  while(pred[i]>=0){p.push(la[i]);i=pred[i];}
  if(!reverse)p.reverse();return p;
 }
 return {get,path,visits};
}
function hist(w){const x=Array(W).fill(0);let N=0;for(const e of w)if(e){x[f[e]]++;x[t[e]]--;N++;}return {x,N};}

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

const mapped=(u)=>u.map(e=>e===null?0:label(e[0],e[1],W));
const w=words(a),[U,V,Z]=[w.U,w.V,w.Z].map(mapped);
const sigma=[5,0,9,4,13,8,17,12,21,16,11,6,15,10,19,14,9,4,13,8,17,12,7,16,11,6,15,10,5,14,9,4,13,8,17,12,7,2,11,6,15,10];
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
for(const [w,triple,N] of [[U,[-8,20,-6],76],[V,[-1,1,3],38],[Z,[1,1,-1],9]]){
 assert.equal(follows(4,w,true),4);const x=hist(w);assert.equal(x.N,N);assert.deepEqual(x.x.slice(a),triple);
}
const pump=[...U,...copy(V,7),...copy(Z,15)];
const ph=hist(pump);
assert.equal(follows(4,pump,true),4);assert.equal(ph.N,477);
assert.deepEqual(S.map(i=>ph.x[i]),[378,-420,0,42,0]);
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
 assert.deepEqual(S.map(i=>P[i]),[9*m,-10*m,0,m,0]);
}

const F=modular(false),B=modular(true);
const lengths=[];let physical=0;
for(let m=1;m<=PP;m++){
 const res=m%PP,sl=sigma[res],N=(159*m-19+sl)/14;
 assert.equal(F.get(term,res,0),sl);assert(Number.isInteger(N));
 let seed=null;
 for(let r=0;r<PP;r++)for(let b=0;b<2;b++){
  const d0=(r-res+PP)%PP;
  if(F.get(4,r,b)+B.get(4,d0,b)!==sl)continue;
  const pre=F.path(4,r,b),post=B.path(4,d0,b),{x}=hist([...pre,...post]),[A,D,T]=x.slice(a);
  const p=(m-D+2*A+T)/42,y=7*p-(A+T)/2,z=15*p-(3*A+T)/2;
  if(![p,y,z].every(v=>Number.isInteger(v)&&v>=0))continue;
  seed={pre,post,fill:[...copy(U,p),...copy(V,y),...copy(Z,z)]};
  break;
 }
 assert(seed,'missing first positive seed at '+m);
 const {pre,post,fill}=seed;
 assert.equal(follows(0,pre),4);assert.equal(follows(4,fill,true),4);assert.equal(follows(4,post),term);
 for(let j=0;j<3;j++){literal([...pre,...fill,...copy(pump,j),...post],m+42*j,N+477*j);physical++;}
 lengths.push(N);
}
const defects=sigma.map((s,r)=>s>=14?r:-1).filter(r=>r>=0);
assert.deepEqual(defects,[6,8,9,12,14,15,20,23,26,29,34,40]);assert.equal(sigma.filter(t=>t===0).length,1);
console.log(JSON.stringify({states:n,edges:k,hT:h[term],slackCap:lim,costBoundCore:us.length,
 coreResidueSlots:NN,forward:F.visits,backward:B.visits,correction:sigma,defects,
 firstPositiveLengths:lengths,literalWitnesses:physical,leastDriftPeriod:42,drift:477}));
