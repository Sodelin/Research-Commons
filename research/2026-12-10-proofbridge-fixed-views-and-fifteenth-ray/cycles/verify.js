// Node verify.js. Exact profile certificate for the denominator-fifteen ray.
const M=require('./certificate.json');
const assert=(x,m)=>{if(!x)throw Error(m)};
const key=x=>String(x);
const eq=(a,b)=>key(a)===key(b);
const add=(a,b)=>a.map((v,i)=>v+b[i]);
const scale=(n,a)=>a.map(v=>n*v);
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const rep=(n,w)=>Array.from({length:n},()=>w.split(' ')).flat();
function graph(S,coord){
 const labels=[-1,...S],width=S.at(-1),todo=[[Array(width).fill(0),[]]],ids=new Map([[JSON.stringify(todo[0]),0]]);
 const raw=[],terminal=[];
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
 const T=todo.length;
 const all=[...raw,...terminal.map(([u,a,b])=>[u,T,a,b])].map(([u,v,a,b])=>({u,v,d:coord.map(j=>+(a===j)-+(b===j)),n:+(a>=0),w:a<0?'s':String(a)+b}));
 const out=Array.from({length:T+1},()=>[]);
 for(const e of all)out[e.u].push(e);
 return {T,all,out};
}
const G=graph(M.menu,M.coord);
assert(G.T===649&&G.all.length===2513,'unexpected graph');
const W=e=>M.den*e.n-dot(M.q,e.d),h=Array(G.T+1).fill(Infinity);h[0]=0;
for(let i=0;i<G.T;i++){
 let changed=false;
 for(const e of G.all){const x=h[e.u]+W(e);if(x<h[e.v]){h[e.v]=x;changed=true;}}
 if(!changed)break;
}
assert(h[0]===0&&h[G.T]===M.k&&h.every(Number.isFinite),'potential endpoints');
for(const e of G.all){e.s=W(e)+h[e.u]-h[e.v];assert(e.s>=0,'negative slack');}
const Q=[[0,0]],S=new Set(Q.map(key));let counts=[0,0];
for(const [u,s] of Q){
 counts[s]++;
 for(const e of G.out[u])if(s+e.s<=1){const v=[e.v,s+e.s],r=key(v);if(!S.has(r)){S.add(r);Q.push(v);}}
}
assert(eq(counts,[650,29])&&S.has(key([G.T,0]))&&!S.has(key([G.T,1])),'slack-one terminal obstruction');
function walk(u,w){
 let d=[0,0,0],n=0,s=0;const p=[u];
 for(const label of w.split(' ')){
  const e=G.out[u].find(e=>e.w===label);assert(e,'unknown step');u=e.v;d=add(d,e.d);n+=e.n;s+=e.s;p.push(u);
 }
 return {u,d,n,s,p};
}
const F=z=>Math.ceil((dot(M.q,z)+M.k)/M.den);
function minimum(z){const n=F(z);return n+ +(M.den*n-dot(M.q,z)-M.k===1)}
const N=m=>Math.ceil((107*m-20)/15)+ +(m%15===2);
const pumpBig=[5,3,6];
function combo(n){return M.pumps.reduce((x,p,i)=>({d:add(x.d,scale(n[i],p.d)),n:x.n+n[i]*p.n}),{d:[0,0,0],n:0});}
for(const p of M.pumps){const a=walk(19,p.w);assert(a.u===19&&a.n===p.n&&a.s===0&&eq(a.d,p.d),'invalid tight return');}
const large=combo(pumpBig);assert(eq(large.d,scale(15,M.z))&&large.n===107,'15-step pump must have correct profile/cost');
assert(M.bases.length===15&&M.bases.every(({m},i)=>m===i+1),'residue coverage');
const mod=x=>(x%15+15)%15;
const [A,B,C]=M.pumps.map(p=>p.d);
const det=A[0]*(B[1]*C[2]-C[1]*B[2])-B[0]*(A[1]*C[2]-C[1]*A[2])+C[0]*(A[1]*B[2]-B[1]*A[2]);
assert(det===15&&M.pumps.every(p=>mod(dot(M.q,p.d))===0)&&mod(7*M.q[1])===1,'pump lattice');
assert(new Set(M.bases.map(b=>mod(dot(M.q,b.d)))).size===15,'each lattice class has a skeleton');
const sc=([x,y,z])=>[-x-y-4*z,-y,5*z+3*y]; // [3a,5b,5c]
assert(eq([0,1,2].map(i=>Math.max(...M.bases.map(b=>sc(b.d)[i]))),[2,5,7]),'conical tail thresholds');
for(const b of M.bases){
 const p=walk(0,b.w),ext=combo(b.c),z=scale(b.m,M.z);
 assert(p.u===G.T&&p.p.includes(19)&&p.n===b.n&&p.s===b.s&&eq(p.d,b.d),'base word');
 assert(b.c.every(x=>x>=0&&Number.isInteger(x))&&eq(add(p.d,ext.d),z)&&p.n+ext.n===N(b.m),'augmented base');
 assert(p.n===minimum(p.d)&&p.s===M.den*minimum(z)-dot(M.q,z)-M.k,'tight or forbidden residual slack of this skeleton');
}
function literal(tokens,target,n){
 const P=new Map(),Q=new Map(),rows=new Set(),z=Array(M.menu.at(-1)+1).fill(0);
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
function replay(b,c,z,n){
 const t=b.w.split(' '),i=walk(0,b.w).p.indexOf(19),w=[...t.slice(0,i)];
 for(let j=0;j<c.length;j++)w.push(...rep(c[j],M.pumps[j].w));
 w.push(...t.slice(i));literal(w,z,n);
}
for(let m=1;m<=150;m++){
 const residue=(m-1)%15,b=M.bases[residue],k=(m-b.m)/15,c=add(b.c,scale(k,pumpBig));
 replay(b,c,scale(m,M.z),N(m));
}
let coneGeometries=0;
for(const b of M.bases)for(let a=0;a<=4;a++)for(let c=0;c<=4;c++)for(let d=0;d<=4;d++){
 const t=[a,c,d],inc=combo(t),z=add(b.d,inc.d);
 assert(b.n+inc.n===minimum(z),'cone formula');replay(b,t,z,minimum(z));coneGeometries++;
}
if(process.argv.includes("--snapshot"))
 console.log(JSON.stringify({t:G.T,zero:G.all.filter(e=>e.s===0).map(e=>[e.u,e.v]),ones:G.all.filter(e=>e.s===1).map(e=>[e.u,e.v]),layer:Q.filter(p=>p[1]===1).map(p=>p[0])}));
else console.log(JSON.stringify({states:G.T+1,edges:G.all.length,tightEdges:G.all.filter(e=>e.s===0).length,zeroSlackLayer:counts[0],oneSlackLayer:counts[1],terminalSlack1:false,skeletons:M.bases.length,literalRayReplays:150,coneGeometries}));
