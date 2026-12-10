'use strict';const assert=require('node:assert/strict');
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



const W=5,S=[0,1,2,3,4],g=sweep(W,S),q=[0,0,6,11,14],den=2;
const adj=Array.from({length:g.states.length},()=>[]);for(const e of g.edges)if(e.a>=0||e.u!==e.v)adj[e.u].push(e);
const h=Array(g.states.length).fill(-1000000),act=Array(h.length).fill(false),K=[0];h[0]=0;act[0]=true;
const we=e=>e.a<0?0:q[e.a]-q[e.b]-den;
for(let i=0;i<K.length;i++){if(i>10000)throw Error('cap');const u=K[i];act[u]=false;
 for(const e of adj[u])if(h[e.v]<h[u]+we(e)){h[e.v]=h[u]+we(e);if(!act[e.v]){act[e.v]=true;K.push(e.v);}}
}
assert.deepEqual([g.states.length,g.edges.length,h[0],h[g.terminal]],[50,217,0,6]);
for(const e of g.edges)assert(h[e.v]>=h[e.u]+we(e));
const tight=adj.map(es=>es.filter(e=>h[e.v]===h[e.u]+we(e)));
function hist(w){const p=Array(5).fill(0);let N=0;for(const e of w)if(e.a>=0){p[e.a]++;p[e.b]--;N++;}return {p,N};}

const seed1='31 01 01',seed2='31 01 02 30 04 21 41 s 01 01',seed4='41 01 04 21 31 32 04 21 31 32 04 21 41 42 04 01 41 s 01 01';
const p7='01 02 40 01 04 21 31 32 04 21 41 s',
      p10='01 04 21 31 32 04 21 41 s 01 02 40';
const decode=w=>w.split(' ');
function follow(u,ws,requireTight=false){
 const es=[];
 for(const t of ws){
  const [a,b]=t==='s'?[-1,-1]:t.split('').map(Number),e=adj[u].find(e=>e.a===a&&e.b===b);
  assert(e,'word edge absent');if(requireTight)assert(tight[u].includes(e));u=e.v;es.push(e);
 }
 return {u,...hist(es)};
}
const P=[4,0,1,2,1],M=[0,6,1,0,1],pP=P.slice(),pM=M.slice();
let base=1,i0=0;
for(const [p,w] of [[P,pP],[M,pM]])for(let i=0;i<W;i++){w[i]=base;i0+=base*p[i];base*=p[i]+1;}
const seen=new Set();let visits=0;
function replay(u,c){
 visits++;assert(visits<20000);
 if(u===g.terminal)return c===0;
 const key=u*base+c;if(seen.has(key))return false;seen.add(key);
 for(const e of adj[u]){
  if(e.a<0){if(replay(e.v,c))return true;continue;}
  if(!P[e.a]||!M[e.b])continue;
  P[e.a]--;M[e.b]--;
  if(replay(e.v,c-pP[e.a]-pM[e.b]))return true;
  P[e.a]++;M[e.b]++;
 }
 return false;
}
assert.equal(replay(0,i0),false);assert.deepEqual([visits,seen.size],[119,84]);
function physical(ws,m,N){
 const plus=new Map(),minus=new Map(),p=Array(5).fill(0);
 ws.forEach((t,i)=>{if(t!=='s'){
  const [a,b]=t.split('').map(Number);assert(a!==b);
  const x=i+a,y=i+b;assert(!plus.has(x)&&!minus.has(y));plus.set(x,i);minus.set(y,i);
  p[a]++;p[b]--;
 }});
 assert.deepEqual(p,[2*m,-3*m,0,m,0]);assert.equal(plus.size,N);assert.equal(minus.size,N);
 const f=new Map([...plus].map(([c,r])=>{assert(minus.has(c));return [r,minus.get(c)];}));
 const s=f.keys().next().value,seen=new Set();let x=s;
 while(!seen.has(x)){assert(f.has(x));seen.add(x);x=f.get(x);}
 assert.equal(x,s);assert.equal(seen.size,N);
}
for(const [u,p] of [[7,p7],[10,p10]])assert.deepEqual(follow(u,decode(p),true),{u,p:[4,-6,0,2,0],N:11});
let physicalChecks=0;
for(const [seed,pump,u,m0] of [[seed1,p7,7,1],[seed4,p10,10,4]]){
 const [pre,...post]=decode(seed);assert.equal(follow(0,[pre]).u,u);
 assert.equal(follow(u,post).u,g.terminal);
 for(let k=0;k<12;k++){
  const m=m0+2*k,word=[pre,...Array.from({length:k},()=>decode(pump)).flat(),...post];
  physical(word,m,Math.ceil((11*m-6)/2));physicalChecks++;
 }
}
physical(decode(seed2),2,9);physicalChecks++;
console.log(JSON.stringify({states:g.states.length,edges:g.edges.length,hT:h[g.terminal],visits,lowerN8:false,physicalChecks,exception:[2,9],eventualStep:2,eventualDrift:11}));
