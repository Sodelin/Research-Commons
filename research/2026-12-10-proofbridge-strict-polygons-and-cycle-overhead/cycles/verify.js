// Node verify.js. Universal cut-count arithmetic and an exact sparse ray replay.
const assert=(x,m)=>{if(!x)throw Error(m)};
const eq=(a,b)=>String(a)===String(b);
const add=(a,b)=>a.map((v,i)=>v+b[i]);
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function literal(S,rows){
 const P=new Map(),Q=new Map(),R=new Set(),prof=new Map(S.map(s=>[s,0])),aAt=new Map,bAt=new Map;
 for(const [r,a,b] of rows){
  assert(S.includes(a)&&S.includes(b)&&a!==b&&!R.has(r)&&!P.has(r+a)&&!Q.has(r+b),'literal sign degree');
  P.set(r+a,r);Q.set(r+b,r);R.add(r);prof.set(a,prof.get(a)+1);prof.set(b,prof.get(b)-1);aAt.set(r,a);bAt.set(r,b);
 }
 const f=new Map;
 for(const [c,r] of P){assert(Q.has(c),'unmatched column');f.set(r,Q.get(c));}
 let cycles=0;const V=new Set;
 for(const r of R)if(!V.has(r)){cycles++;let u=r;while(!V.has(u)){V.add(u);u=f.get(u);}assert(u===r,'misoriented permutation');}
 return {cycles,profile:S.map(s=>prof.get(s)),aAt,bAt,f};
}
function primitive(u,v,w,m){
 const g=gcd(w-v,v-u),L=(w-u)/g,a=(w-v)/g,rows=[];
 for(let j=0;j<m;j++)for(let r=0;r<L;r++){
  rows.push([j*(w-u+2)+g*r,r+a<L?w:u,v]);
 }
 return {rows,L,p:[a*m,-L*m,(L-a)*m]};
}
let primitiveReplays=0;
for(let u=-2;u<=1;u++)for(let v=u+1;v<=u+5;v++)for(let w=v+1;w<=v+6;w++)for(let m=1;m<=5;m++){
 const P=primitive(u,v,w,m),r=literal([u,v,w],P.rows);
 assert(eq(r.profile,P.p)&&r.cycles===m&&P.rows.length===m*P.L,'disconnected primitive copies');
 primitiveReplays++;
}
// Exhaust all one/two bad cut intervals in a small range and every normal-up interval
// subset meeting their support; check the arithmetic consequence for all feasible cut capacities.
let intervalReplays=0;
for(let L=2;L<=6;L++){
 const specs=[];for(let s=0;s<3;s++)for(let d=1;d<=L;d++)specs.push([s,d]);
 for(let i=0;i<specs.length;i++)for(let j=-1;j<=i;j++){
  const B=j<0?[specs[i]]:[specs[i],specs[j]],bad=new Map;
  for(const [s,d] of B)for(let t=s;t<s+d;t++)bad.set(t,1+(bad.get(t)||0));
  const candidates=[];
  for(let s=-(L-2);s<=L+1;s++){
   const cuts=Array.from({length:L-1},(_,i)=>s+i);if(cuts.some(t=>bad.has(t)))candidates.push(cuts);
  }
  const U=new Map;function f(j,n){
   if(j===candidates.length){assert(n<=Math.min(2*L-2,4)*B.length,'interval charging inequality');intervalReplays++;return;}
   f(j+1,n);const C=candidates[j];if(C.every(t=>(U.get(t)||0)<(1+(bad.get(t)||0)))){
    C.forEach(t=>U.set(t,(U.get(t)||0)+1));f(j+1,n+1);C.forEach(t=>U.set(t,U.get(t)-1));
   }
  }
  f(0,0);
 }
}
function charge(L,m,rows){
 const S=[...new Set(rows.flatMap(x=>x.slice(1)))].sort((a,b)=>a-b),{cycles,profile,f,aAt,bAt}=literal(S,rows);
 const required=S.map(i=>i===0?(L-1)*m:i===1?-L*m:i===L?m:0);
 assert(cycles===1&&eq(profile,required),'charge test input not a single target cycle');
 if(m===1)return;
 const k=rows.length-L*m,U=[],D=[];let kw=0;
 for(const [r,v] of f){
  const a=aAt.get(r),b=bAt.get(v);
  if(a===L){if(b===1)U.push(r);else kw++;}
  if(v<r&&b!==1)D.push([v,r]);
 }
 assert(D.length+kw<=k&&U.length>=m-kw,'exception destination separation');
 const bad=new Map;
 for(const [v,r] of D)for(let t=v;t<r;t++)bad.set(t,1+(bad.get(t)||0));
 const up=new Map;
 for(const r of U){
  let hit=false;for(let t=r;t<r+L-1;t++){if(bad.has(t))hit=true;up.set(t,1+(up.get(t)||0));}
  assert(hit,'normal long-up interval would close primitive subcycle');
 }
 for(const [t,n] of up)assert(n<=1+(bad.get(t)||0),'cut capacity');
 assert(U.length<=Math.min(2*L-2,4)*D.length&&m<=Math.min(2*L-2,4)*k,'connected overhead');
}
const S=[0,1,2,3,5],coord=[0,3,5],Q=[2,0,-1],G=(()=>{
 const labels=[-1,...S],W=5,F=[[Array(W).fill(0),[]]],ids=new Map([[JSON.stringify(F[0]),0]]),E=[],Z=[];
 function id(d,p){p.sort((x,y)=>x[0]-y[0]);const k=JSON.stringify([d,p]);if(!ids.has(k)){ids.set(k,F.length);F.push([d,p]);}return ids.get(k);}
 for(let u=0;u<F.length;u++)for(const a of labels)for(const b of labels){
  if(a===b?a>=0:Math.min(a,b)<0)continue;
  const d=[...F[u][0],0];let p=F[u][1].map(v=>v.slice());
  if(a>=0){
   if(d[a]&1||d[b]&2)continue;d[a]|=1;d[b]|=2;
   const x=p.find(v=>v[1]===a),y=p.find(v=>v[0]===b);
   if(x&&x===y){if(p.length===1)Z.push([u,a,b]);continue;}
   p=p.filter(v=>v!==x&&v!==y);p.push([x?x[0]:a,y?y[1]:b]);
  }
  if(d[0]!==0&&d[0]!==3)continue;E.push([u,id(d.slice(1),p.map(([c,e])=>[c-1,e-1])),a,b]);
 }
 const T=F.length,edges=[...E,...Z.map(([u,a,b])=>[u,T,a,b])].map(([u,v,a,b])=>({u,v,w:a<0?'s':String(a)+b,n:+(a>=0),d:coord.map(j=>+(a===j)-+(b===j))})),out=Array.from({length:T+1},()=>[]);
 for(const e of edges)out[e.u].push(e);
 return {T,edges,out};
})();
assert(G.T===173&&G.edges.length===705,'wrong sparse sweep');
const cold=e=>e.n-Q.reduce((s,x,i)=>s+x*e.d[i],0),h=G.out.map(()=>Infinity);h[0]=0;
for(let i=0;i<G.T;i++){let ch=false;for(const e of G.edges){const b=h[e.u]+cold(e);if(b<h[e.v]){h[e.v]=b;ch=true;}}if(!ch)break;}
assert(h[0]===0&&h[G.T]===-2&&G.edges.every(e=>cold(e)+h[e.u]-h[e.v]>=0),'invalid dual lower bound');
function walk(u,w){let d=[0,0,0],n=0;const v=[u];for(const s of w){const e=G.out[u].find(e=>e.w===s);assert(e,'unknown transition');u=e.v;n+=e.n;d=add(d,e.d);v.push(u);}return {u,d,n,v};}
const base='51 01 01 01 01'.split(' '),pump='01 03 51 35 01 01 51 s'.split(' '),A=walk(0,base),B=walk(47,pump);
assert(A.u===G.T&&A.v[2]===47&&A.n===5&&eq(A.d,[4,0,1])&&B.u===47&&B.n===7&&eq(B.d,[4,0,1]),'ray base or return');
for(let m=1;m<=128;m++){
 const t=[...base.slice(0,2),...Array.from({length:m-1},()=>pump).flat(),...base.slice(2)],rows=t.flatMap((x,r)=>x==='s'?[]:[[r,+x[0],+x[1]]]);
 const p=literal(S,rows);assert(p.cycles===1&&eq(p.profile,[4*m,-5*m,0,0,m])&&rows.length===7*m-2,'exact ray geometry');
 charge(5,m,rows);
}
console.log(JSON.stringify({primitiveReplays,intervalReplays,sparseEdges:G.edges.length,literalExactRayReplays:128}));
