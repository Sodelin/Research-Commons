// Exact 3D polar and fourth cone replay, no packages: node verify.js.
// Sweep adapted from Downard and Dot's exact fractional-ray packet, 72111761.
const cuts=[[[1,0,1],2,15,"42 02"],[[-1,1,-1],2,8,"14 s 30"],[[1,-2,2],4,45,"42 43 43 04"],[[0,-2,1],3,17,"23 03 40"],[[0,1,-1],3,44,"24 34 41"],[[2,-2,2],4,26,"03 41 43 01"],[[-2,0,-1],4,14,"40 14 10 24"],[[-1,0,0],3,2,"40 12 14 s"],[[0,-1,1],3,46,"14 42 43"],[[-1,2,-2],4,43,"40 24 34 34"],[[-1,0,-1],2,14,"20 24"],[[1,0,0],3,23,"21 04 41"],[[2,0,1],4,35,"41 01 42 04"],[[-1,-2,1],4,13,"40 12 13 23"],[[0,2,-1],3,15,"34 02 30"],[[1,2,-1],4,26,"04 21 31 32"]];
const expected=[[[0,0,2],1,-2],[[0,-1,1],1,-3],[[-3,4,5],1,-2],[[-3,1,2],1,-3],[[-2,1,4],1,-2],[[-3,2,5],1,-2],[[3,-4,-5],1,-2],[[-2,0,0],1,-2],[[0,0,-2],1,-2],[[2,-1,-4],1,-2],[[3,-2,-5],1,-2],[[2,0,0],1,-2],[[3,-1,-2],1,-3],[[-2,-1,4],2,-6],[[-6,1,4],2,-6],[[-1,-2,-1],1,-2],[[-2,-1,0],1,-2],[[0,1,-1],1,-3],[[2,1,0],1,-2],[[6,-1,-4],2,-6],[[1,2,1],1,-2],[[2,1,-4],2,-6]];
const assert=(x,m)=>{if(!x)throw Error(m)};
const eq=(a,b)=>String(a)===String(b);
const add=(a,b)=>a.map((v,j)=>v+b[j]);
const scale=(n,a)=>a.map(v=>n*v);
const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0);
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function graph(){
 const labels=[-1,0,1,2,3,4],todo=[[Array(4).fill(0),[]]],ids=new Map([[JSON.stringify(todo[0]),0]]);
 const raw=[],terminal=[];
 function state(occ,paths){paths.sort((x,y)=>x[0]-y[0]);const key=JSON.stringify([occ,paths]);if(!ids.has(key)){ids.set(key,todo.length);todo.push([occ,paths]);}return ids.get(key)}
 for(let u=0;u<todo.length;u++){
  const [occ,paths]=todo[u];
  for(const a of labels)for(const b of labels){
   if(a<0?b>=0:(b<0||a===b))continue;
   const next=[...occ,0];let ps=paths.map(p=>[...p]);
   if(a>=0){
    if(next[a]&1||next[b]&2)continue;
    next[a]|=1;next[b]|=2;
    const q=ps.find(p=>p[1]===a),r=ps.find(p=>p[0]===b);
    if(q&&q===r){if(ps.length===1)terminal.push([u,49,a,b]);continue;}
    ps=ps.filter(p=>p!==q&&p!==r);ps.push([q?q[0]:a,r?r[1]:b]);
   }
   if(next[0]!==0&&next[0]!==3)continue;
   raw.push([u,state(next.slice(1),ps.map(([x,y])=>[x-1,y-1])),a,b]);
  }
 }
 const E=[...raw,...terminal].map(([u,v,a,b])=>({u,v,d:[0,3,4].map(j=>+(a===j)-+(b===j)),n:+(a>=0),w:a<0?'s':String(a)+b}));
 assert(todo.length===49&&E.length===217,'sweep size');
 return E
}
const edges=graph(),out=Array.from({length:50},(_,u)=>edges.filter(e=>e.u===u)),internal=edges.filter(e=>e.u>0&&e.v<49);
assert(internal.length===168,'internal edge count');
function walk(state,word){
 let u=state, d=[0,0,0],n=0;const p=[u];
 for(const w of word.split(' ')){const e=out[u].find(e=>e.w===w);assert(e,'unknown sweep step');u=e.v;n+=e.n;d=add(d,e.d);p.push(u)}
 return {u,d,n,p};
}
for(const [d,n,u,w] of cuts){
 const q=walk(u,w);assert(q.u===u&&eq(q.d,d)&&q.n===n&&q.p.every(x=>x>0&&x<49)&&new Set(q.p.slice(0,-1)).size===q.p.length-1,'invalid cycle cut');
}
for(const d of [[1,0,0],[1,0,1],[0,-1,1]])for(const s of [-1,1])
 assert(cuts.some(r=>eq(r[0],scale(s,d))),'missing independent opposite constraint');
const V=new Map;
for(let i=0;i<cuts.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
 const [[d,a],[e,b],[f,c]]=[cuts[i],cuts[j],cuts[k]],h=cross(e,f),g=cross(f,d),l=cross(d,e);
 let den=dot(d,h);if(!den)continue;
 let q=h.map((v,i)=>v*a+g[i]*b+l[i]*c);
 if(den<0){den=-den;q=q.map(x=>-x);}
 if(cuts.some(([d,n])=>dot(q,d)>n*den))continue;
 const p=q.reduce((s,x)=>gcd(s,x),den);q=q.map(x=>x/p);den/=p;V.set(String([...q,den]),[q,den]);
}
assert(V.size===22&&expected.length===22&&expected.every(([q,den])=>V.has(String([...q,den]))),'polar vertices mismatch');
function reachTight(o){
 const Q=[0],S=new Set(Q);for(const u of Q)for(const e of o[u])if(!S.has(e.v)){S.add(e.v);Q.push(e.v)}
 return S.has(49)
}
function potential(q,den,k){
 const h=Array(50).fill(Infinity);h[0]=0;
 for(let i=0;i<49;i++){
  let change=false;for(const e of edges){const x=h[e.u]+den*e.n-dot(q,e.d);if(x<h[e.v]){h[e.v]=x;change=true}}
  if(!change)break
 }
 assert(h[0]===0&&h[49]===k&&h.every(Number.isFinite),'potential endpoints');
 const slack=e=>den*e.n-dot(q,e.d)+h[e.u]-h[e.v];
 assert(edges.every(e=>slack(e)>=0),'potential inequality');
 const tight=out.map(os=>os.filter(e=>slack(e)===0));
 assert(reachTight(tight),'no accepted tight path');
 return {h,tight};
}
for(const [q,den,k] of expected)potential(q,den,k);
const {tight}=potential([-2,0,0],1,-2);
const base=[],cir=[];
function summarize(p){return {displacement:p.reduce((s,e)=>add(s,e.d),[0,0,0]),word:p.map(e=>e.w).join(' '),verts:[p[0].u,...p.map(e=>e.v)]}}
function path(u,S,p){
 if(u===49){base.push(summarize(p));return}
 for(const e of tight[u])if(!S.has(e.v))path(e.v,new Set([...S,e.v]),[...p,e]);
}
function circ(u,v,S,p){
 for(const e of tight[v])if(e.v===u)cir.push(summarize([...p,e]));else if(e.v>u&&e.v<49&&!S.has(e.v))circ(u,e.v,new Set([...S,e.v]),[...p,e]);
}
path(0,new Set([0]),[]);for(let u=1;u<49;u++)circ(u,u,new Set([u]),[]);
assert(base.length===1&&base[0].word==='14 10 10 10'&&cir.length===8,'new face enumeration');
const U=[-3,0,-1],A=[-2,0,-1],D=[-1,1,-1],E=[-1,0,-1];
assert(eq(base[0].displacement,U),'base displacement');
const [r1,r2]=[[1,4,3,2,8,25,11,35,30,13,15,22,17,20,24],[14,19,23,39]].map(a=>new Set(a));
assert([...r1].every(v=>!r2.has(v))&&[1,2,3].every(v=>r1.has(v)),'disjoint tight cycle components');
const allowed=[[A,D,add(A,D),scale(2,D)],[A,E]];
for(const c of cir){
 const k=c.verts.every(v=>r1.has(v))?0:c.verts.every(v=>r2.has(v))?1:-1;
 assert(k>=0&&allowed[k].some(d=>eq(d,c.displacement)),'incomplete or cross-component cycle');
}
const words={first:'14 10',last:'10',to1:'10',portal:'30 13 s',a:'20 04 10 10',d:'30 14 s',e:'24 20'};
function check(u,w,v,d,n){const p=walk(u,w);assert(p.u===v&&eq(p.d,d)&&p.n===n,'template not exact');return p}
check(0,words.first,2,[-1,0,-1],2);check(2,words.to1,1,[-1,0,0],1);check(1,words.last,49,[-1,0,0],1);
const p=check(2,words.portal,1,[-1,0,0],2);assert(p.p[2]===19,'portal misses E hub');
check(1,words.a,1,A,4);check(2,words.d,2,D,2);check(19,words.e,19,E,2);
function direct(tokens,target,n){
 const U=new Map(),V=new Map(),rows=new Set(),profile=[0,0,0,0,0];
 for(const [r,ab] of tokens.entries())if(ab!=='s'){
  const [a,b]=Array.from(ab,Number);assert(a!==b&&!U.has(r+a)&&!V.has(r+b),'column degree');
  U.set(r+a,r);V.set(r+b,r);rows.add(r);profile[a]++;profile[b]--;
 }
 const to=new Map();for(const [c,r] of U){assert(V.has(c),'unmatched column');to.set(r,V.get(c))}
 const start=rows.values().next().value,seen=new Set();let r=start;
 while(!seen.has(r)){assert(to.has(r),'invalid successor');seen.add(r);r=to.get(r)}
 assert(r===start&&seen.size===rows.size,'not exactly one cycle');
 assert(eq([profile[0],profile[3],profile[4]],target)&&rows.size===n,'literal profile or length');
}
const repeat=(n,w)=>Array.from({length:n},()=>w.split(' ')).flat();
let checked=0;
for(let a=0;a<=20;a++)for(let d=0;d<=20;d++)for(let e=0;e<=20;e++){
 const z=add(U,add(scale(a,A),add(scale(d,D),scale(e,E))));
 const n=4+4*a+2*d+2*e;
 assert(n===-2*z[0]-2,'dual cost');
 const middle=e?['30','13',...repeat(e,words.e),'s']:['10'];
 direct(['14','10',...repeat(d,words.d),...middle,...repeat(a,words.a),'10'],z,n+ +(e>0));checked++;
}
console.log(JSON.stringify({edges:edges.length,internal:internal.length,circuitCuts:cuts.length,dualVertices:V.size,halfIntegral:expected.filter(x=>x[1]===2).length,forNewCone:{tightSimplePaths:base.length,tightSimpleCircuits:cir.length,literalGeometryReplays:checked}}));
