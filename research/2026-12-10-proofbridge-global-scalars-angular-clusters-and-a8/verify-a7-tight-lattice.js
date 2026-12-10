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
assert.equal(g0.states.length,136338);assert.equal(g0.edges.length,507341);assert.equal(h[g0.terminal],7);assert.equal(h[0],0);
for(let u=0;u<adj.length;u++)for(const e of adj[u]){
 e.sl=h[e.v]-h[u]-(e.a<0?0:q[e.a]-q[e.b]-scale);assert(e.sl>=0);
}

const tight=adj.map(es=>es.filter(e=>e.sl===0)), back=Array.from({length:h.length},()=>[]);
for(const es of tight)for(const e of es)back[e.v].push(e.u);
const was=new Uint8Array(h.length),order=[];
for(let u=0;u<h.length;u++)if(!was[u]){
 const st=[[u,0]];was[u]=1;
 while(st.length){
  const o=st.at(-1);if(o[1]===tight[o[0]].length){order.push(o[0]);st.pop();continue;}
  const v=tight[o[0]][o[1]++].v;if(!was[v]){was[v]=1;st.push([v,0]);}
 }
}
const comp=new Int32Array(h.length).fill(-1),scc=[];
for(const u of order.reverse())if(comp[u]<0){
 let st=[u];comp[u]=scc.length;
 for(let i=0;i<st.length;i++)for(const v of back[st[i]])if(comp[v]<0){comp[v]=scc.length;st.push(v);}
 scc.push(st);
}
const useful=scc.filter(xs=>xs.length>1);
console.log('SCC_SUMMARY',useful.map(xs=>[xs.length,Math.min(...xs),xs.reduce((a,u)=>a+tight[u].filter(e=>comp[e.v]===comp[u]).length,0)]));

const M=40,I=comp[4],rho=new Int8Array(h.length).fill(-1),todo=[4];rho[4]=0;
let checked=0;
for(let i=0;i<todo.length;i++){
 const u=todo[i];
 for(const e of tight[u])if(comp[e.v]===I){
  const r=((e.a===8)-(e.b===8))-3*((e.a===7)-(e.b===7))-2*((e.a===9)-(e.b===9));
  const target=(rho[u]+r+M)%M;
  if(rho[e.v]<0){rho[e.v]=target;todo.push(e.v);}
  assert.equal(rho[e.v],target);
  checked++;
 }
}
assert.equal(useful.length,1);
assert.equal(todo.length,129);assert.equal(checked,153);
const tightSelf=g0.edges.filter(e=>e.u===e.v && ((e.a<0?0:q[e.a]-q[e.b]-scale)===0));
assert(tightSelf.every(e=>e.a<0));console.log({tightScc:todo.length,verifiedInternalArcs:checked,tightSkips:tightSelf.length,distinctPotential:new Set([...rho.filter(x=>x>=0)]).size});
