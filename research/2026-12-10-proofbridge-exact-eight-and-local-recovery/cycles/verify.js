// Node verify.js. Exact finite minima on the last three diameter-six sample rays.
const DATA=require('./certificate.json'),assert=(x,m)=>{if(!x)throw Error(m)};
const key=x=>String(x),eq=(a,b)=>key(a)===key(b);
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
 const out=Array.from({length:T+1},()=>[]);
 for(const e of all)out[e.u].push(e);
 return {T,all,out};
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
 return h;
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
 const G=graph(M.menu,M.coord);assert(G.T+1===M.states&&G.all.length===M.edges,'unexpected sweep');
 const h=potential(G,M);
 const F=z=>Math.ceil((dot(M.q,z)+M.k)/M.den),mod=x=>(x%M.den+M.den)%M.den;
 assert(new Set(M.cones.map(x=>mod(dot(M.q,x.d)))).size===M.den,'missing lattice class');
 const [A,B,C]=M.pump.map(p=>p.d),det=A[0]*(B[1]*C[2]-C[1]*B[2])-B[0]*(A[1]*C[2]-C[1]*A[2])+C[0]*(A[1]*B[2]-B[1]*A[2]);
 assert(det===M.det&&Math.abs(det)===M.den&&M.pump.every(p=>mod(dot(M.q,p.d))===0),'pump lattice index');
 for(let i=0;i<3;i++)assert(M.rows.every((a,j)=>dot(a,M.pump[i].d)===(i===j?M.den:0)),'invalid inverse axes');
 assert(eq(M.rows.map(a=>Math.max(...M.cones.map(b=>dot(a,b.d)))),M.threshold),'conical tail threshold');
 function combo(n){return M.pump.reduce((x,p,i)=>({d:add(x.d,scale(n[i],p.d)),n:x.n+n[i]*p.n}),{d:[0,0,0],n:0});}
 for(const p of M.pump){
  const r=walk(G,p.u,p.w);assert(r.u===p.u&&r.n===p.n&&r.s===0&&eq(r.d,p.d),'tight return');
 }
 const big=combo(M.big);assert(eq(big.d,scale(M.den,M.z))&&big.n===dot(M.q,M.z),'period pump');
 for(const b of M.cones){
  const r=walk(G,0,b.w);assert(r.u===G.T&&M.pump.every(p=>r.p.includes(p.u))&&r.n===b.n&&r.s===b.slack&&eq(r.d,b.d)&&r.n===F(b.d),'cone skeleton');
 }
 for(const b of M.ray){
  const r=walk(G,0,b.w),ext=combo(b.c),z=scale(b.m,M.z),p=b.alt?[b.alt,...M.pump.slice(1)]:M.pump;
  if(b.alt){const a=walk(G,b.alt.u,b.alt.w);assert(a.u===b.alt.u&&a.n===M.pump[0].n&&a.s===0&&eq(a.d,M.pump[0].d),'alternative same-displacement return');}
  assert(b.m%M.den===b.r&&b.m===(b.r||M.den)&&b.c.every(x=>x>=0&&Number.isInteger(x))&&r.u===G.T&&p.every((p,i)=>(b.c[i]===0&&M.big[i]===0)||r.p.includes(p.u))&&eq(add(r.d,ext.d),z)&&r.n+ext.n===F(z),'ray base');
 }
 function replay(b,c,z,n){
  const t=b.w.split(' '),p=walk(G,0,b.w).p,w=[],loops=b.alt?[b.alt,...M.pump.slice(1)]:M.pump;
  for(let i=0;i<t.length;i++){for(let j=0;j<c.length;j++)if(i===p.indexOf(loops[j].u))w.push(...rep(c[j],loops[j].w));w.push(t[i]);}
  literal(w,z,n,M);
 }
 for(let m=1;m<=128;m++){const b=M.ray[m%M.den],z=scale(m,M.z);replay(b,add(b.c,scale((m-b.m)/M.den,M.big)),z,F(z));}
 let cones=0;
 for(const b of M.cones)for(let a=0;a<4;a++)for(let c=0;c<4;c++)for(let d=0;d<4;d++){
  const t=[a,c,d],x=combo(t),z=add(b.d,x.d),n=b.n+x.n;assert(n===F(z),'cone formula');replay(b,t,z,n);cones++;
 }
 console.log(JSON.stringify({menu:M.menu,states:G.T+1,edges:G.all.length,vertexTerminal:h[G.T],period:M.den,slope:dot(M.q,M.z),skeletons:M.cones.length,thresholdNumerators:M.threshold,literalRayReplays:128,literalConeReplays:cones}));
}
