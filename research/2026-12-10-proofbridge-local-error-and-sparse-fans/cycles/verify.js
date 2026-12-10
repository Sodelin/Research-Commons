// Exact certificates for two first-gap five-offset menus. Node verify.js.
const DATA=require('./certificate.json');
const assert=(x,m)=>{if(!x)throw Error(m)};
const eq=(a,b)=>String(a)===String(b);
const add=(a,b)=>a.map((v,i)=>v+b[i]);
const scale=(n,a)=>a.map(v=>n*v);
const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0);
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const rep=(n,w)=>Array.from({length:n},()=>w.split(' ')).flat();
function graph(S,coord){
 const labels=[-1,...S], width=S.at(-1), todo=[[Array(width).fill(0),[]]],ids=new Map([[JSON.stringify(todo[0]),0]]);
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
    if(q&&q===r){if(ps.length===1)terminal.push([u,a,b]);continue;}
    ps=ps.filter(p=>p!==q&&p!==r);ps.push([q?q[0]:a,r?r[1]:b]);
   }
   if(next[0]!==0&&next[0]!==3)continue;
   raw.push([u,state(next.slice(1),ps.map(([x,y])=>[x-1,y-1])),a,b]);
  }
 }
 const T=todo.length;
 const all=[...raw,...terminal.map(([u,a,b])=>[u,T,a,b])].map(([u,v,a,b])=>({u,v,d:coord.map(j=>+(a===j)-+(b===j)),n:+(a>=0),w:a<0?'s':String(a)+b}));
 return {T,all,inside:all.filter(e=>e.u>0&&e.v<T),out:Array.from({length:T+1},(_,u)=>all.filter(e=>e.u===u))};
}
function radius(G,reverse){
 const out=Array.from({length:G.T},(_,u)=>G.inside.filter(e=>reverse?e.v===u:e.u===u).map(e=>reverse?e.u:e.v));
 const Q=[1],d=new Map([[1,0]]);for(const u of Q)for(const v of out[u])if(!d.has(v)){d.set(v,d.get(u)+1);Q.push(v);}
 assert(d.size===G.T-1,'hub disconnected');return Math.max(...d.values());
}
function walk(G,u,w){
 let d=[0,0,0],n=0;const p=[u];
 for(const label of w.split(' ')){const e=G.out[u].find(e=>e.w===label);assert(e,'unknown step');u=e.v;d=add(d,e.d);n+=e.n;p.push(u);}
 return {u,d,n,p};
}
function vertices(C){
 const V=new Map;
 for(let i=0;i<C.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
  const [a,b,c]=[C[i],C[j],C[k]],h=cross(b.d,c.d),g=cross(c.d,a.d),l=cross(a.d,b.d);
  let den=dot(a.d,h);if(!den)continue;
  let q=h.map((v,i)=>v*a.n+g[i]*b.n+l[i]*c.n);
  if(den<0){den=-den;q=q.map(x=>-x);}
  if(C.some(r=>dot(q,r.d)>r.n*den))continue;
  const p=q.reduce((s,x)=>gcd(s,x),den);q=q.map(x=>x/p);den/=p;V.set(String([...q,den]),[q,den]);
 }
 return V;
}
function potential(G,q,den,k){
 const h=Array(G.T+1).fill(Infinity);h[0]=0;for(let i=0;i<G.T;i++){
  let change=false;for(const e of G.all){const x=h[e.u]+den*e.n-dot(q,e.d);if(x<h[e.v]){h[e.v]=x;change=true}}
  if(!change)break
 }
 assert(h[0]===0&&h[G.T]===k&&h.every(Number.isFinite),'potential endpoints');
 const slack=e=>den*e.n-dot(q,e.d)+h[e.u]-h[e.v];
 assert(G.all.every(e=>slack(e)>=0),'invalid dual inequality');
 const Q=[0],seen=new Set(Q);for(const u of Q)for(const e of G.out[u])if(slack(e)===0&&!seen.has(e.v)){seen.add(e.v);Q.push(e.v)}
 assert(seen.has(G.T),'no tight accepted path');return slack;
}
function direct(tokens,target,n,menu,coord){
 const U=new Map(),V=new Map(),rows=new Set(),profile=Array(menu.at(-1)+1).fill(0);
 for(const [r,ab] of tokens.entries())if(ab!=='s'){
  const [a,b]=Array.from(ab,Number);assert(menu.includes(a)&&menu.includes(b)&&a!==b&&!U.has(r+a)&&!V.has(r+b),'literal column degree');
  U.set(r+a,r);V.set(r+b,r);rows.add(r);profile[a]++;profile[b]--;
 }
 const to=new Map();for(const [c,r] of U){assert(V.has(c),'unmatched column');to.set(r,V.get(c));}
 const start=rows.values().next().value,seen=new Set();let r=start;
 while(!seen.has(r)){assert(to.has(r),'invalid successor');seen.add(r);r=to.get(r);}
 assert(r===start&&seen.size===rows.size,'not exactly one cycle');
 assert(eq(coord.map(i=>profile[i]),target)&&rows.size===n,'literal profile/length');
}
function quarter(G,M){
 const {q,den,k,words,pumps}=M.quarter, sl=potential(G,q,den,k);
 const tight=G.out.map(o=>o.filter(e=>sl(e)===0)),paths=[],cir=[];
 function f(u,vis,p){if(u===G.T){paths.push(p);return}for(const e of tight[u])if(!vis.has(e.v))f(e.v,new Set([...vis,e.v]),[...p,e]);}
 function g(u,v,vis,p){for(const e of tight[v])if(e.v===u)cir.push([...p,e]);else if(e.v>u&&e.v<G.T&&!vis.has(e.v))g(u,e.v,new Set([...vis,e.v]),[...p,e]);}
 f(0,new Set([0]),[]);for(let u=1;u<G.T;u++)g(u,u,new Set([u]),[]);
 const d=p=>p.reduce((s,e)=>add(s,e.d),[0,0,0]);
 assert(paths.length===1&&paths[0].map(e=>e.w).join(' ')==='52 12 12 12'&&d(paths[0])[1]===0&&cir.length===3,'tight classification size');
 const detached=cir.filter(p=>d(p)[1]!==0);
 assert(detached.length===1&&eq(d(detached[0]),[0,-2,1]),'only nonzero p3 circuit');
 const remote=new Set(detached.flat().map(e=>e.u));
 assert([...paths.flat(),...cir.filter(p=>!d(p)[1]).flat()].every(e=>!remote.has(e.u)&&!remote.has(e.v)),'remote tight component not detached');
 const bounded=[[0,0,0,0,0,0]],seen=new Set(bounded.map(String)),nmax=10,slmax=1,target=[0,-3,3];
 for(const [u,n,x,y,z,s] of bounded){
  assert(!(u===G.T&&eq([x,y,z],target)),'m=3 achieves excluded baseline');
  for(const e of G.out[u]){
   const nn=n+e.n,dd=add([x,y,z],e.d),ss=s+sl(e);
   if(nn>nmax||ss>slmax||dd.some((v,i)=>Math.abs(v-target[i])>nmax-nn))continue;
   const v=[e.v,nn,...dd,ss],key=String(v);if(!seen.has(key)){seen.add(key);bounded.push(v);}
  }
 }
 for(const p of pumps){
  const u=walk(G,p.u,p.w);assert(u.u===p.u&&eq(u.d,p.d)&&u.n===p.n&&den*p.n===dot(q,p.d),'bad ray pump');
 }
 assert(eq(add(pumps[0].d,add(scale(2,pumps[1].d),scale(2,pumps[2].d))),[0,-4,4])&&pumps[0].n+2*pumps[1].n+2*pumps[2].n===15,'pump total');
 const optimum=m=>Math.ceil((15*m-6)/4)+ +(m%4===2||m===3);
 for(const [m,w] of Object.entries(words)){const p=walk(G,0,w);assert(p.u===G.T&&eq(p.d,[0,-Number(m),Number(m)])&&p.n===optimum(Number(m)),'base ray word');if(!['1','3'].includes(m))assert(p.p.includes(19)&&p.p.includes(101),'base misses pump');}
 for(let m=1;m<=128;m++){
  const base=m<=3?m:[4,5,2,7][m%4], t=(m-base)/4, w=words[base], toks=w.split(' '), b=walk(G,0,w);
  const at19=b.p.indexOf(19),at101=b.p.indexOf(101), out=[];
  for(let i=0;i<toks.length;i++){
   if(i===at19)out.push(...rep(t,pumps[0].w),...rep(2*t,pumps[1].w));
   if(i===at101)out.push(...rep(2*t,pumps[2].w));
   out.push(toks[i]);
  }
  direct(out,[0,-m,m],optimum(m),M.menu,M.coord);
 }
 return {tightPaths:paths.length,tightCircuits:cir.length,m3Closure:bounded.length,literalRayReplays:128};
}
for(const M of DATA){
 const G=graph(M.menu,M.coord);assert(G.T+1===M.states&&G.all.length===M.edges&&G.inside.length===M.internal,'sweep counts');
 assert(radius(G,false)===M.hubRadius&&radius(G,true)===M.hubRadius,'hub radius');
 for(const r of M.cut){const p=walk(G,r.u,r.word);assert(p.u===r.u&&p.n===r.n&&eq(p.d,r.d)&&p.p.every(v=>v>0&&v<G.T),'invalid circuit cut');}
 for(let i=0;i<6;i++){
  const r=M.unit[i], d=Array.from({length:3},(_,j)=> j===i%3?(i<3?1:-1):0),p=walk(G,1,r.word);
  assert(eq(r.d,d)&&p.u===1&&eq(p.d,d)&&p.n===r.n&&p.n<=7&&M.cut.some(x=>x.u===1&&x.word===r.word),'missing unit bound');
 }
 const base=walk(G,0,M.base);assert(base.u===G.T&&eq(base.d,[-1,0,0])&&base.n===2&&base.p[1]===1,'base does not enter hub');
 const H=vertices(M.cut);assert(H.size===M.V.length&&M.V.every(({q,den})=>H.has(String([...q,den]))),'polar vertices mismatch');
 for(const {q,den,k} of M.V)potential(G,q,den,k);
 const ray=M.menu[3]===3?[0,-1,1]:[0,-2,1];
 assert(Math.max(...M.V.map(({q,den})=>4*dot(q,ray)/den))===15,'quarter slope');
 let unitGeometries=0;
 for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let c=-3;c<=3;c++){
  const tgt=[a,b,c], delta=[a+1,b,c], toks=['12']; let n=2;
  delta.forEach((v,i)=>{const j=v<0?i+3:i;toks.push(...rep(Math.abs(v),M.unit[j].word));n+=Math.abs(v)*M.unit[j].n;});
  toks.push('10');direct(toks,tgt,n,M.menu,M.coord);unitGeometries++;
 }
 const result={menu:M.menu,states:M.states,edges:M.edges,internal:M.internal,cut:M.cut.length,vertices:H.size,denominator4:M.V.filter(v=>v.den===4).length,quarterRay:ray,unitGeometries};
 if(M.quarter)result.quarter=quarter(G,M);
 console.log(JSON.stringify(result));
}
