// Node verify.js. Exact finite minima on the 51/11 and 133/12 rays and their cones.
const DATA=require('./certificate.json');
const assert=(x,m)=>{if(!x)throw Error(m)};
const key=x=>String(x), eq=(a,b)=>key(a)===key(b);
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const add=(a,b)=>a.map((v,i)=>v+b[i]),scale=(n,a)=>a.map(v=>n*v);
const rep=(n,w)=>Array.from({length:n},()=>w.split(' ')).flat();
function graph(S,coord){
 const labels=[-1,...S],width=S.at(-1),todo=[[Array(width).fill(0),[]]],ids=new Map([[JSON.stringify(todo[0]),0]]),raw=[],terminal=[];
 function state(occ,paths){paths.sort((x,y)=>x[0]-y[0]);const k=JSON.stringify([occ,paths]);if(!ids.has(k)){ids.set(k,todo.length);todo.push([occ,paths]);}return ids.get(k)}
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
 const T=todo.length,all=[...raw,...terminal.map(([u,a,b])=>[u,T,a,b])].map(([u,v,a,b])=>({u,v,d:coord.map(j=>+(a===j)-+(b===j)),n:+(a>=0),w:a<0?'s':String(a)+b}));
 const out=Array.from({length:T+1},()=>[]),inc=out.map(()=>[]);
 for(const e of all){out[e.u].push(e);inc[e.v].push(e);}
 return {T,all,out,inc};
}
function walk(G,u,w){
 let d=[0,0,0],n=0,s=0;const p=[u];
 for(const label of w.split(' ')){
  const e=G.out[u].find(e=>e.w===label);assert(e,'unknown step');u=e.v;d=add(d,e.d);n+=e.n;s+=e.s;p.push(u);
 }
 return {u,d,n,s,p};
}
function potential(G,M){
 const W=e=>M.den*e.n-dot(M.q,e.d),h=G.out.map(()=>Infinity);h[0]=0;
 for(let i=0;i<G.T;i++){
  let changed=false;
  for(const e of G.all){const x=h[e.u]+W(e);if(x<h[e.v]){h[e.v]=x;changed=true;}}
  if(!changed)break;
 }
 assert(h[0]===0&&h[G.T]===M.k&&h.every(Number.isFinite),'potential endpoints');
 for(const e of G.all){e.s=W(e)+h[e.u]-h[e.v];assert(e.s>=0,'negative slack');}
}
function reach(seed,adj){
 const Q=[seed],S=new Set(Q);for(const u of Q)for(const v of adj[u])if(!S.has(v)){S.add(v);Q.push(v);}
 return S;
}
const secondarySnapshots=[];
function secondary(G,sigma){
 const L=sigma+1,adj=Array.from({length:L*(G.T+1)},()=>[]),rev=adj.map(()=>[]),edges=[];
 for(const e of G.all)for(let s=0;s+e.s<=sigma;s++){
  const u=e.u*L+s,v=e.v*L+s+e.s,w=dot(e.d,[1,3,1]);adj[u].push(v);rev[v].push(u);edges.push({u,v,w});
 }
 const t=G.T*L+sigma,F=reach(0,adj),B=reach(t,rev),live=new Set([...F].filter(u=>B.has(u))),E=edges.filter(e=>live.has(e.u)&&live.has(e.v)),h=adj.map(()=>-Infinity);h[0]=0;
 for(let i=0;i<live.size;i++){let change=false;for(const {u,v,w} of E)if(h[u]+w>h[v]){h[v]=h[u]+w;change=true;}if(!change)break;}
 assert(h[0]===0&&[...live].every(i=>Number.isFinite(h[i]))&&E.every(({u,v,w})=>h[u]+w<=h[v]),'secondary potential invalid');
 secondarySnapshots.push({sigma,live:[...live].sort((a,b)=>a-b).map(i=>[i,h[i]]),edges:E.map(({u,v,w})=>[u,v,w])});
 return {v:live.size,e:E.length,val:h[t],cy:false};
}
function exclude(G,tl,nmax,smax){
 const B=[[G.T,smax]],live=new Set(B.map(key));
 for(const [v,s] of B)for(const e of G.inc[v])if(e.s<=s){
  const p=[e.u,s-e.s],k=key(p);if(!live.has(k)){live.add(k);B.push(p);}
 }
 if(!live.has('0,0'))return {forward:0,reverse:B.length};
 const Q=[[0,0,0,0,0,0]],seen=new Set(Q.map(key));
 for(const [u,n,x,y,z,s] of Q){
  assert(!(u===G.T&&eq([x,y,z],tl)&&n===nmax),'excluded early target is attainable');
  for(const e of G.out[u]){
   const nn=n+e.n,dd=add([x,y,z],e.d),ss=s+e.s;
   if(nn>nmax||ss>smax||dd.some((x,i)=>Math.abs(x-tl[i])>nmax-nn)||!live.has(key([e.v,ss])))continue;
   const p=[e.v,nn,...dd,ss],k=key(p);if(!seen.has(k)){seen.add(k);Q.push(p);}
  }
 }
 return {forward:Q.length,reverse:B.length};
}
function literal(tokens,target,n,M){
 const P=new Map(),Q=new Map(),rows=new Set(),z=Array(7).fill(0);
 for(const [r,ab] of tokens.entries())if(ab!=='s'){
  const [a,b]=Array.from(ab,Number);assert(M.menu.includes(a)&&M.menu.includes(b)&&a!==b&&!P.has(r+a)&&!Q.has(r+b),'literal column degree');
  P.set(r+a,r);Q.set(r+b,r);rows.add(r);z[a]++;z[b]--;
 }
 const to=new Map();for(const [c,r] of P){assert(Q.has(c),'unmatched column');to.set(r,Q.get(c));}
 const start=rows.values().next().value,seen=new Set();let r=start;
 while(!seen.has(r)){assert(to.has(r),'invalid successor');seen.add(r);r=to.get(r);}
 assert(r===start&&seen.size===rows.size,'not exactly one cycle');
 assert(eq(M.coord.map(i=>z[i]),target)&&rows.size===n,'literal profile or length');
}
for(const M of DATA){
 const G=graph(M.menu,M.coord);assert(G.T+1===M.raw.states&&G.all.length===M.raw.edges,'unexpected sweep');
 potential(G,M);
 const second=M.secondary?[secondary(G,0),secondary(G,1)]:[];
 if(M.secondary)assert(JSON.stringify(second)===JSON.stringify([M.secondary.slack0,M.secondary.slack1]),'wrong secondary intercept');
 const F=z=>Math.ceil((dot(M.q,z)+M.k)/M.den);
 const slack=(z,n)=>M.den*n-dot(M.q,z)-M.k;
 const form=z=>{const f=F(z),s=slack(z,f),ell=dot(z,[1,3,1]);return f+ +(M.secondary!=null&&s<2&&ell>second[s].val);};
 const N=m=>F(scale(m,M.z))+ +(M.extraEarly.includes(m)||M.extraResidues.includes(m%M.den));
 const mod=x=>(x%M.den+M.den)%M.den;
 assert(new Set(M.bases.map(x=>mod(dot(M.q,x.d)))).size===M.den,'missing lattice class');
 const [A,B,C]=M.pumps.map(p=>p.d),det=A[0]*(B[1]*C[2]-C[1]*B[2])-B[0]*(A[1]*C[2]-C[1]*A[2])+C[0]*(A[1]*B[2]-B[1]*A[2]);
 assert(det===M.det&&Math.abs(det)===M.den&&M.pumps.every(p=>mod(dot(M.q,p.d))===0),'pump lattice index');
 for(let i=0;i<3;i++)assert(M.scaled.every((a,j)=>dot(a,M.pumps[i].d)===(i===j?M.den:0)),'invalid inverse axes');
 assert(eq(M.scaled.map(a=>Math.max(...M.bases.map(b=>dot(a,b.d)))),M.threshold),'conical tail threshold');
 function combo(n){return M.pumps.reduce((x,p,i)=>({d:add(x.d,scale(n[i],p.d)),n:x.n+n[i]*p.n}),{d:[0,0,0],n:0});}
 for(const p of M.pumps){const r=walk(G,p.u,p.w);assert(r.u===p.u&&r.n===p.n&&r.s===0&&eq(r.d,p.d),'tight return');}
 const big=combo(M.big);assert(eq(big.d,scale(M.den,M.z))&&big.n===dot(M.q,M.z),'period pump');
 for(const b of M.bases){
  const p=walk(G,0,b.w),ext=combo(b.c),z=scale(b.m,M.z);
  assert(b.m%M.den===b.r&&b.c.every(x=>Number.isInteger(x)&&x>=0)&&p.u===G.T&&M.ports.every(u=>p.p.includes(u))&&p.n===b.n&&p.s===b.s&&eq(p.d,b.d),'skeleton');
  assert(eq(add(p.d,ext.d),z)&&p.n+ext.n===N(b.m)&&p.n===form(b.d)&&N(b.m)===form(z),'augmented base');
 }
 const E=new Map;
 for(const b of M.early){
  const p=walk(G,0,b.w),z=scale(b.m,M.z);assert(p.u===G.T&&eq(p.d,z)&&p.n===b.n&&p.n===N(b.m),'early word');E.set(b.m,b.w);
 }
 const exclusion=M.early.filter(x=>x.exclusion&&M.extraEarly.includes(x.m)).map(({m})=>({m,...exclude(G,scale(m,M.z),F(scale(m,M.z)),slack(scale(m,M.z),F(scale(m,M.z))))}));
 assert(eq(exclusion.map(r=>r.m),M.extraEarly),'missing exceptional early check');
 function replay(b,c,z,n){
  const t=b.w.split(' '),p=walk(G,0,b.w).p,w=[];
  for(let i=0;i<t.length;i++){
   for(let j=0;j<c.length;j++)if(i===p.indexOf(M.pumps[j].u))w.push(...rep(c[j],M.pumps[j].w));
   w.push(t[i]);
  }
  literal(w,z,n,M);
 }
 for(let m=1;m<=128;m++){
  const b=M.bases[m%M.den],z=scale(m,M.z);if(m<b.m){assert(E.has(m),'uncovered positive m');literal(E.get(m).split(' '),z,N(m),M);}
  else replay(b,add(b.c,scale((m-b.m)/M.den,M.big)),z,N(m));
 }
 let cones=0;
 for(const b of M.bases)for(let a=0;a<4;a++)for(let c=0;c<4;c++)for(let d=0;d<4;d++){
  const t=[a,c,d],x=combo(t),z=add(b.d,x.d),n=b.n+x.n;assert(n===form(z),'cone formula');replay(b,t,z,n);cones++;
 }
 if(!process.argv.includes("--secondary-snapshot")) console.log(JSON.stringify({menu:M.menu,states:G.T+1,edges:G.all.length,secondary:second,exclusions:exclusion,skeletons:M.bases.length,literalRayReplays:128,literalConeReplays:cones}));
}

if(process.argv.includes("--secondary-snapshot")) console.log(JSON.stringify(secondarySnapshots));
