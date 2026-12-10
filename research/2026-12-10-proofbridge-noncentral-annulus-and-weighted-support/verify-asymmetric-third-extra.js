'use strict';
const assert=require('node:assert/strict');
function bruteK(b,m,extra,cap=8000000){
 const P=new Map([[0,b*m],[b+1,m]]),Q=new Map([[1,(b+1)*m]]);
 for(const t of extra){P.set(t,(P.get(t)||0)+1);Q.set(t,(Q.get(t)||0)+1);}
 const plus=[...P],minus=[...Q],N=(b+1)*m+extra.length;
 const rows=new Set(),cols=new Set(),path=[];
 let visits=0;
 function go(i,r){
  visits++;
  if(i===N)return r===0;
  if(rows.has(r))return false;
  rows.add(r);
  for(const pa of plus)if(pa[1]>0){
   const a=pa[0],c=r+a;
   if(cols.has(c))continue;
   cols.add(c);pa[1]--;
   for(const qb of minus)if(qb[1]>0&&(i>0||qb[0]===extra[0])){
    const b=qb[0],next=c-b;
    if(i===N-1?next!==0:rows.has(next))continue;
    qb[1]--;path.push([a,b]);
    if(go(i+1,next))return true;
    path.pop();qb[1]++;
    
   }
   pa[1]++;cols.delete(c);
   
  }
  rows.delete(r);return false;
 }
 const yes=go(0,0);
 return {yes,visits};
}function sweep(width,allowed) {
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

const expectedR3=[[[-2,-2,-1],[-2,-2,2],[-2,-2,4],[-2,-1,-1],[-2,-1,2],[-2,-1,3],[-2,-1,4],[-2,0,2],[-2,0,4],[-2,2,2],[-2,2,3],[-2,2,4],[-2,3,4],[-2,4,4],[-1,-1,3],[-1,-1,4],[-1,2,4],[-1,3,3],[-1,3,4],[-1,4,4],[0,2,4],[2,3,4],[2,4,4]],[[-1,-1,4]],[]];
const populations=[[3,2,66,20525],[3,3,53,170400],[3,4,37,326185],
 [4,5,87,5015337],[4,6,63,8222233],[4,7,40,12428307]];
let cases=0,visits=0;
for(const [R,m,expectedCount,expectedVisit] of populations){
 const found=[];let count=0,visit=0;
 for(let a=1-R;a<=1+R;a++)for(let b=a;b<=1+R;b++)for(let c=b;c<=1+R;c++){
  if(Math.abs(a-1)+Math.abs(b-1)+Math.abs(c-1)<m+2)continue;
  const x=[a,b,c],ans=bruteK(2,m,x);
  if(ans.yes)found.push(x);count++;visit+=ans.visits;
 }
 assert.deepEqual(found,R===3?expectedR3[m-2]:[]);
 assert.equal(count,expectedCount);assert.equal(visit,expectedVisit);
 cases+=count;visits+=visit;
}
function k2(set){
 return set.has(-1)||set.has(-2)&&(set.has(2)||set.has(4));
}
const other=[-2,-1,2,4];
for(let mask=0;mask<1<<other.length;mask++){
 const S=new Set([0,1,3,...other.filter((_,i)=>mask>>i&1)]);
 if(!S.has(-2)&&!S.has(4)||k2(S))continue;
 assert.equal(expectedR3[0].some(w=>w.every(x=>S.has(x))),S.has(2)&&S.has(4));
}
function literal(m,k,word) {
 let r=0;const rows=new Set(),cols=new Set(),hist=new Map();
 for(const [a,b] of word){
  const c=r+a;assert(!rows.has(r));rows.add(r);assert(!cols.has(c));cols.add(c);
  hist.set(a,(hist.get(a)||0)+1);hist.set(b,(hist.get(b)||0)-1);r=c-b;
 }
 assert.equal(r,0);assert.equal(word.length,3*m+k);
 for(const [a,n] of hist)assert.equal(n,a===0?2*m:a===1?-3*m:a===3?m:0);
 assert.equal(hist.get(0),2*m);assert.equal(hist.get(1),-3*m);assert.equal(hist.get(3),m);
}
literal(2,3,[[3,0],[3,1],[0,1],[0,2],[0,4],[0,1],[0,1],[4,1],[2,1]]);
literal(3,3,[[0,-1],[3,1],[0,1],[0,4],[0,1],[0,1],[-1,1],[-1,1],[0,1],[3,1],[3,1],[4,-1]]);
const menus=[{"b":2,"R":4,"s":1,"S":[0,1,3,5],"q":[3,0,2,0],"scale":2,"states":174,"edges":497,"terminal":2,"hMin":-10,"hMax":2},{"b":2,"R":4,"s":-1,"S":[-3,0,1,3],"q":[7,13,0,10],"scale":9,"states":806,"edges":2251,"terminal":9,"hMin":-67,"hMax":14},{"b":2,"R":5,"s":1,"S":[0,1,3,6],"q":[16,0,31,37],"scale":18,"states":650,"edges":1793,"terminal":9,"hMin":-213,"hMax":25},{"b":2,"R":5,"s":-1,"S":[-4,0,1,3],"q":[4,3,0,1],"scale":2,"states":4026,"edges":11027,"terminal":1,"hMin":-25,"hMax":4},{"b":3,"R":5,"s":1,"S":[0,1,4,6],"q":[4,0,3,1],"scale":3,"states":814,"edges":2267,"terminal":3,"hMin":-26,"hMax":3}];
for(const C of menus){
 const {S,q,scale:d}=C, A=S.map(x=>x-S[0]), w=A.at(-1)+1;
 const Q=Array(w).fill(0);A.forEach((a,i)=>Q[a]=q[i]);
 const {states,edges,terminal}=sweep(w,A);
 assert.equal(states.length,C.states);assert.equal(edges.length,C.edges);
 const adj=Array.from({length:states.length},()=>[]);
 for(const {u,v,a,b} of edges)adj[u].push([v,a<0?0:Q[a]-Q[b]-d]);
 const h=Array(states.length).fill(-Infinity),seen=new Uint8Array(states.length),todo=[0];h[0]=0;seen[0]=1;
 for(let i=0;i<todo.length;i++){
  assert(i<=15*states.length);
  const u=todo[i];seen[u]=0;
  for(const [v,wt] of adj[u])if(h[v]<h[u]+wt){
   h[v]=h[u]+wt;if(!seen[v]){seen[v]=1;todo.push(v);}
  }
 }
 assert(h.every(Number.isSafeInteger));
 assert.equal(h[0],0);assert.equal(h[terminal],C.terminal);
 assert.equal(Math.min(...h),C.hMin);assert.equal(Math.max(...h),C.hMax);
 for(const {u,v,a,b} of edges)assert(h[v]>=h[u]+(a<0?0:Q[a]-Q[b]-d));
 const m0=Q[-S[0]]*C.b+Q[C.b+1-S[0]]-(C.b+1)*Q[1-S[0]];
 const F=C.R===4||C.b===3?2:3;
 assert.equal(m0*(F-1),d*((C.b+1)*(F-1)+1));assert.equal(C.terminal*(F-1),d);
}
console.log(JSON.stringify({cases,visits,sparseMenus:menus.length,literalWitnesses:2}));
