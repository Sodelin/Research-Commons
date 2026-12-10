'use strict';
const assert=require('node:assert/strict');
const R=(w)=>w.slice().reverse().map(([a,b])=>[b,a]);
const reflect=(w,D)=>w.map(([a,b])=>[D-a,D-b]);
function add(w,A,B,n){assert(n>=0);for(let i=0;i<n;i++)w.push([A,B]);}
function phase(a,b,l,q){
 const D=a+b;
 if(l===1)return R(phase(a,b,-1,-q));
 if(l===0){
  if(q<0)return R(phase(a,b,0,-q));
  if(q===0)return [[0,a],[D,0],[a,D]];
  if(q===1)return [[D,b],[0,a]];
  if(q===2)return [[D,0],[D,a],[0,a],[0,b],[0,b]];
  const w=[[D,a]];add(w,D,b,q-1);w.push([0,b]);add(w,0,a,q-1);return w;
 }
 assert.equal(l,-1);
 if(q< -b)return R(reflect(phase(a,b,-1,a-b-q),D));
 const w=[];
 if(q<=0){add(w,b,0,a-b-q);add(w,b,a,b+q);add(w,b,D,-q);}
 else if(q<=a-b){add(w,D,a,q);add(w,b,a,b);add(w,b,0,a-b-q);}
 else if(q<=a){add(w,0,a,q-a+b);add(w,b,a,a-q);add(w,D,a,q);}
 else {const e=q-a;add(w,0,a,b+e);w.push([D,a]);add(w,D,b,e);add(w,D,a,a-1);}
 return w;
}
function masses(a,b,l,q){
 return new Map([[0,(a-b)*l+q],[a,b*l-q],[b,-a*l-q],[a+b,q]]);
}
function amp(p){return [...p.values()].reduce((n,e)=>n+Math.max(0,e),0);}
function equals(p,q){
 for(const [t,v] of p)assert.equal(v||0,q.get(t)||0);
 for(const [t,v] of q)assert.equal(v||0,p.get(t)||0);
}
function literal(w,want){
 const rows=new Set(),cols=new Set(),p=new Map();let r=0;
 for(const [a,b] of w){
  const c=r+a;assert(!rows.has(r));rows.add(r);assert(!cols.has(c));cols.add(c);
  p.set(a,(p.get(a)||0)+1);p.set(b,(p.get(b)||0)-1);r=c-b;
 }
 assert.equal(r,0);equals(p,want);
}
function gcd(a,b){return b?gcd(b,a%b):a;}
let parallelogramCases=0;
for(let a=3;a<=21;a++)for(let b=1;b<a;b++)if(gcd(a,b)===1)
 for(let l=-1;l<=1;l++)for(let q=-36;q<=36;q++){
  const p=masses(a,b,l,q),w=phase(a,b,l,q);
  assert.equal(w.length,l===0&&q===0?3:l===0&&Math.abs(q)===2?5:amp(p));literal(w,p);parallelogramCases++;
 }
function sweep(width=4) {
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
  for(let a=0;a<width;a++)for(let b=0;b<width;b++){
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
    const w=Number(a===0)-Number(b===0)-Number(a===3)+Number(b===3);
    edges.push({u,v:once(next),a,b,w});
   }
  }
 }
 return {states,edges,terminal:ids.get(terminal)};
}
const G=sweep(4),h=[0,3,0,2,-1,1,1,3,-5,1,0,2],qv=[3,0,0,3];
assert.equal(G.states.length,12);assert.equal(G.edges.length,39);assert.equal(G.terminal,7);
for(const e of G.edges)assert(h[e.v]>=h[e.u]+(e.a<0?0:qv[e.a]-qv[e.b]-2));
function follow(tokens,start=0){
 let node=start;const p=new Map();
 for(const v of tokens){
  const a=v==='s'?-1:Number(v[0]),b=v==='s'?-1:Number(v[1]);
  const e=G.edges.filter(e=>e.u===node&&e.a===a&&e.b===b);assert.equal(e.length,1);node=e[0].v;
  if(a>=0){p.set(a,(p.get(a)||0)+1);p.set(b,(p.get(b)||0)-1);}
 }
 return [node,p];
}
assert.equal(follow(['3'+'2','s'])[0],3);assert.equal(follow(['31','01'])[0],3);
const pump=['02','30','01'];const [returnNode,adds]=follow(pump,3);assert.equal(returnNode,3);
equals(adds,new Map([[0,1],[1,-1],[2,-1],[3,1]]));assert.equal(follow(['01'],3)[0],G.terminal);
function sortedLiteral(tokens){
 const rm=new Map(),pm=new Map();
 tokens.forEach((v,i)=>{if(v!=='s'){
  const a=i+Number(v[0]),b=i+Number(v[1]);assert(!rm.has(b));rm.set(b,i);assert(![...pm.values()].includes(a));pm.set(i,a);
 }});
 let r=pm.keys().next().value;const start=r,seen=new Set();
 for(let i=0;i<pm.size;i++){assert(!seen.has(r));seen.add(r);r=rm.get(pm.get(r));assert(r!==undefined);}
 assert.equal(r,start);return pm.size;
}
function checkWord(tokens,x,y,n){
 const [w,p]=follow(tokens);assert.equal(w,G.terminal);
 equals(p,new Map([[0,x],[1,-2*x+y],[2,x-2*y],[3,y]]));assert.equal(sortedLiteral(tokens),n);
}
checkWord(['21','02','10'],0,0,3);checkWord(['21','01'],1,0,2);
for(let q=1;q<=128;q++){
 const middle=[];for(let j=1;j<q;j++)middle.push(...pump);
 checkWord(['32','s',...middle,'01'],q,q,3*q-1);
 checkWord(['31','01',...middle,'01'],q+1,q,3*q);
}
console.log(JSON.stringify({parallelogramCases,sweepStates:12,sweepEdges:39,consecutiveWitnesses:258}));
