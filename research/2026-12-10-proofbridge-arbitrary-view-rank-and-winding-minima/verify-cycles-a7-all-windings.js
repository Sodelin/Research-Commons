'use strict';
// Exact integer-only replay. Node 24; no external packages or inputs.
const assert=require('node:assert/strict');
function sweep(width,allowed) {
 const key=(status,partner)=>JSON.stringify([status,partner]);
 const initial=key(Array(width).fill(0),Array(width).fill(-1));
 const terminal='terminal';
 const states=[initial], ids=new Map([[initial,0]]), edges=[];
 const once=(name)=>{if(!ids.has(name)){ids.set(name,states.length);states.push(name);}return ids.get(name);};
 const advance=(status,partner)=>{
  if(status[0]===1||status[0]===2)return null;
  return key([...status.slice(1),0],[...partner.slice(1).map(x=>x<0?-1:x-1),-1]);
 };
 for(let u=0;u<states.length;u++){
  if(states[u]===terminal)continue;
  const [S,P]=JSON.parse(states[u]), skip=advance(S,P);
  if(skip!==null)edges.push({u,v:once(skip),a:-1,b:-1,w:0});
  for(const a of allowed)for(const b of allowed){
   if(a===b||(S[a]&1)||(S[b]&2))continue;
   const status=S.slice(),partner=P.slice(),x=P[a],y=P[b];
   status[a]|=1;status[b]|=2;
   let next=null;
   if(x===b){
    if(P.filter(t=>t>=0).length===2)next=terminal;
   } else {
    const X=x<0?a:x,Y=y<0?b:y;
    partner[a]=partner[b]=-1;partner[X]=Y;partner[Y]=X;
    next=advance(status,partner);
   }
   if(next!==null){
    edges.push({u,v:once(next),a,b});
   }
  }
 }
 return {states,edges,terminal:ids.get(terminal)};
}

const a=7,D=8,T=9,S=[0,1,a,D,T],W=a+3,scale=5,q=Array(W).fill(0);
q[a]=39;q[D]=47;q[T]=51;
const g0=sweep(W,S),adj=Array.from({length:g0.states.length},()=>[]);
for(const e of g0.edges)if(e.a>=0||e.u!==e.v)adj[e.u].push(e);
const h=new Int32Array(g0.states.length).fill(-1000000),inq=new Uint8Array(h.length),work=[0];h[0]=0;inq[0]=1;
for(let i=0;i<work.length;i++){
 if(i>=3e6)throw Error("potential-cap");
 const u=work[i];inq[u]=0;
 for(const e of adj[u]){
  const w=e.a<0?0:q[e.a]-q[e.b]-scale;
  if(h[e.v]<h[u]+w){h[e.v]=h[u]+w;if(!inq[e.v]){inq[e.v]=1;work.push(e.v);}}
 }
}
assert.equal(g0.states.length,136338);assert.equal(g0.edges.length,507341);assert.equal(h[g0.terminal],7);
for(let u=0;u<adj.length;u++)for(const e of adj[u]){
 e.sl=h[e.v]-h[u]-(e.a<0?0:q[e.a]-q[e.b]-scale);assert(e.sl>=0);
}

const PP=40, lim=7, NN=PP*h.length;
const inward=Array.from({length:h.length},()=>[]);
for(const es of adj)for(const e of es){inward[e.v].push(e);e.r=((e.a===8)-(e.b===8))-3*((e.a===7)-(e.b===7))-2*((e.a===9)-(e.b===9));}
function modular(start,reverse){
 const ds=new Uint8Array(NN).fill(255),pred=new Int32Array(NN).fill(-1),lab=new Uint8Array(NN),layers=Array.from({length:lim+1},()=>[]);
 const init=start*PP;layers[0].push(init);ds[init]=0;
 
 for(let i=0;i<=lim;i++)for(let k=0;k<layers[i].length;k++){
  const p=layers[i][k];if(ds[p]!==i)continue;
  const u=Math.floor(p/PP),r=p%PP;
  for(const e of (reverse?inward[u]:adj[u])){
   const s=i+e.sl;if(s>lim)continue;
   const T=(reverse?e.u:e.v)*PP+(r+(reverse?-e.r:e.r)+PP)%PP;
   if(s>=ds[T])continue;
   ds[T]=s;pred[T]=p;lab[T]=e.a<0?0:10*e.a+e.b+1;layers[s].push(T);
  }
 }

 function path(u,r){
  let i=u*PP+r,p=[];
  while(pred[i]>=0){p.push(lab[i]===0?'s':('0'+(lab[i]-1)).slice(-2));i=pred[i];}
  if(!reverse)p.reverse();
  return p;
 }
 return {ds,path};
}
function count(w){const P=Array(10).fill(0);let cost=0;for(const x of w)if(x!=='s'){P[+x[0]]++;P[+x[1]]--;cost++;}return [P[7],P[8],P[9],cost];}

const sigma=[2,0,3,1,4,2,5,3,6,4,7,5,3,6,4,2,5,3,6,4,2,5,3,1,4,2,5,3,6,4,2,5,3,1,4,2,5,3,1,4];
const U='01 01 01 01 07 81 81 01 01 01 09 07 81 81 81 01 01 09 07 01 81 81 81 01 09 07 01 01 81 81 81 09 07 01 01 01 81 81 s 07 01 01 01 01 81 s'.split(' ');
const V='01 01 01 01 07 91 71 01 01 01 07 01 01 91 71 01 07 01 01 01 01 81 s'.split(' ');
const Z='01 01 01 01 09 71 s s s s s 81 s'.split(' ');
function follow(u,w,requireTight=false){
 for(const tok of w){
  const [a,b]=tok==='s'?[-1,-1]:tok.split('').map(Number);
  const e=adj[u].find(e=>e.a===a&&e.b===b);
  assert(e,'word edge missing '+[u,tok]);
  if(requireTight)assert.equal(e.sl,0);
  u=e.v;
 }
 return u;
}
for(const [w,x] of [[U,[-6,14,-4,44]],[V,[-1,1,2,22]],[Z,[1,1,-1,7]]]){
 assert.equal(follow(4,w,true),4);assert.deepEqual(count(w),x);
}
function copies(w,n){assert(Number.isInteger(n)&&n>=0);return Array.from({length:n},()=>w).flat();}
const pump=[...U,...copies(V,10),...copies(Z,16)];
assert.equal(follow(4,pump,true),4);
assert.deepEqual(count(pump),[0,40,0,376]);
const hist=Array(W).fill(0);for(const tok of pump)if(tok!=='s'){hist[+tok[0]]++;hist[+tok[1]]--;}
assert.deepEqual(S.map(t=>hist[t]),[280,-320,0,40,0]);
function literal(word,m,N){
 const p=new Map(),plus=new Map(),minus=new Map();
 word.split(' ').forEach((x,r)=>{if(x!=='s'){
  const a=Number(x[0]),b=Number(x[1]);assert(S.includes(a)&&S.includes(b)&&a!==b);
  assert(!plus.has(r+a)&&!minus.has(r+b));
  plus.set(r+a,r);minus.set(r+b,r);p.set(a,(p.get(a)||0)+1);p.set(b,(p.get(b)||0)-1);
 }});
 assert.equal(plus.size,N);assert.equal(minus.size,N);for(const c of plus.keys())assert(minus.has(c));
 const f=new Map([...plus].map(([c,r])=>[r,minus.get(c)])),start=f.keys().next().value,hit=new Set();
 let r=start;while(!hit.has(r)){assert(f.has(r));hit.add(r);r=f.get(r);}
 assert.equal(r,start);assert.equal(hit.size,N);
 for(const [t,n] of [[0,7*m],[1,-8*m],[7,0],[8,m],[9,0]])assert.equal(p.get(t)||0,n);
}

const F=modular(0,false),B=modular(g0.terminal,true);
const first=[], witnessSet=new Set();
for(let m=1;m<=PP;m++){
 const res=m%PP,sl=sigma[res],bound=(47*m-7+sl)/5;
 assert(Number.isSafeInteger(bound));
 assert.equal(F.ds[g0.terminal*PP+res],sl);
 let seed=null;
 for(let r=0;r<PP;r++){
  const b=(r-res+PP)%PP;
  if(F.ds[4*PP+r]+B.ds[4*PP+b]!==sl)continue;
  const pre=F.path(4,r),post=B.path(4,b),[a,d,t]=count([...pre,...post]);
  const x=(m-d+3*a+2*t)/40,y=10*x-a-t,z=16*x-2*a-t;
  if(![x,y,z].every(v=>Number.isInteger(v)&&v>=0))continue;
  seed={pre,post,fill:[...copies(U,x),...copies(V,y),...copies(Z,z)]};
  break;
 }
 assert(seed,'missing first positive residue seed '+m);
 const {pre,post,fill}=seed;
 assert.equal(follow(0,pre),4);
 assert.equal(follow(4,post),g0.terminal);
 assert.equal(follow(4,fill,true),4);
 for(let j=0;j<3;j++){
  const word=[...pre,...fill,...copies(pump,j),...post].join(' ');
  const turn=m+PP*j;assert(!witnessSet.has(turn));witnessSet.add(turn);
  literal(word,turn,bound+376*j);
 }
 first.push(bound);
}
assert.equal(sigma.filter(t=>t===0).length,1);
console.log(JSON.stringify({states:g0.states.length,edges:g0.edges.length,hT:h[g0.terminal],modulus:PP,
  correction:sigma,firstPositiveLengths:first,literalWitnesses:witnessSet.size,leastDriftPeriod:40,drift:376}));
