// Exact certificates for all diameter-six five-offset slopes and a diameter-five carry-forward.
// Node verify.js, no packages. Numbers are small exact integers in binary64.
const DATA=require('./certificate.json');
const assert=(x,m)=>{if(!x)throw Error(m)};
const key=x=>String(x);
const eq=(a,b)=>key(a)===key(b);
const add=(a,b)=>a.map((v,i)=>v+b[i]);
const scale=(n,a)=>a.map(v=>n*v);
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const rep=(n,w)=>Array.from({length:n},()=>w.split(' ')).flat();
function graph(S,coord){
 const labels=[-1,...S], width=S.at(-1), todo=[[Array(width).fill(0),[]]],ids=new Map([[JSON.stringify(todo[0]),0]]);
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
 const out=Array.from({length:T+1},()=>[]),inc=Array.from({length:T+1},()=>[]);
 for(const e of all){out[e.u].push(e);inc[e.v].push(e);}
 const live=new Set([T]),Q=[T];for(const v of Q)for(const e of inc[v])if(!live.has(e.u)){live.add(e.u);Q.push(e.u);}
 const dead=out.map((_,u)=>u).filter(u=>!live.has(u)),usable=all.filter(e=>live.has(e.u)&&live.has(e.v));
 const internal=e=>e.u>0&&e.v<T;
 return {T,all,out,inc,live,dead,usable,inside:usable.filter(internal),rawInside:all.filter(internal)};
}
function radius(G,reverse){
 const out=Array.from({length:G.T},()=>[]);
 for(const e of G.inside)if(reverse)out[e.v].push(e.u);else out[e.u].push(e.v);
 const Q=[1],d=new Map([[1,0]]);for(const u of Q)for(const v of out[u])if(!d.has(v)){d.set(v,d.get(u)+1);Q.push(v);}
 assert(d.size===G.T-1-G.dead.length,'hub disconnected');return Math.max(...d.values());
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
  const p=q.reduce((s,x)=>gcd(s,x),den);q=q.map(x=>x/p);den/=p;V.set(key([...q,den]),[q,den]);
 }
 return V;
}
function potential(G,{q,den,k}){
 const h=Array(G.T+1).fill(Infinity);h[0]=0;
 const w=G.usable.map(e=>den*e.n-dot(q,e.d));
 for(let i=0;i<G.T;i++){
  let change=false;for(let j=0;j<G.usable.length;j++){const e=G.usable[j],x=h[e.u]+w[j];if(x<h[e.v]){h[e.v]=x;change=true}}
  if(!change)break
 }
 assert(h[0]===0&&h[G.T]===k&&[...G.live].every(u=>Number.isFinite(h[u])),'potential endpoints');
 const slack=e=>den*e.n-dot(q,e.d)+h[e.u]-h[e.v];
 assert(G.usable.every(e=>slack(e)>=0),'invalid dual inequality');
 const Q=[0],seen=new Set(Q);for(const u of Q)for(const e of G.out[u])if(G.live.has(e.v)&&slack(e)===0&&!seen.has(e.v)){seen.add(e.v);Q.push(e.v)}
 assert(seen.has(G.T),'no tight accepted path');return slack;
}
function direct(tokens,target,n,S,coord){
 const P=new Map(),Q=new Map(),rows=new Set(),profile=Array(S.at(-1)+1).fill(0);
 for(const [r,ab] of tokens.entries())if(ab!=='s'){
  const [a,b]=Array.from(ab,Number);assert(S.includes(a)&&S.includes(b)&&a!==b&&!P.has(r+a)&&!Q.has(r+b),'literal column degree');
  P.set(r+a,r);Q.set(r+b,r);rows.add(r);profile[a]++;profile[b]--;
 }
 const to=new Map();for(const [c,r] of P){assert(Q.has(c),'unmatched column');to.set(r,Q.get(c));}
 const start=rows.values().next().value,seen=new Set();let r=start;
 while(!seen.has(r)){assert(to.has(r),'invalid successor');seen.add(r);r=to.get(r);}
 assert(r===start&&seen.size===rows.size,'not exactly one cycle');
 assert(eq(coord.map(i=>profile[i]),target)&&rows.size===n,'literal profile/length');
 return S.map(i=>profile[i]);
}
function menus(){
 const classes=[];for(let a=1;a<6;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<6;c++){
  const S=[0,a,b,c,6],R=S.map(x=>6-x).reverse();
  if(key(S)<=key(R))classes.push(key(S));
 }
 assert(eq(classes,DATA.diameter6.map(M=>key(M.S))),'diameter-six reflection coverage');
}
menus();
for(const M of DATA.diameter6){
 const G=graph(M.S,M.coord),R=Math.max(radius(G,false),radius(G,true));
 assert(G.T+1===M.stats.states&&G.all.length===M.stats.edges&&G.rawInside.length===M.stats.internal&&G.inside.length===M.liveInternal,'sweep counts');
 assert(eq(G.dead,M.stats.unreachableBk)&&radius(G,false)===M.stats.distanceFw&&(G.dead.length?R<=10:radius(G,true)===M.stats.distanceBk),'hub/trim');
 if(M.S[1]===2){
  assert(eq(G.dead,[276,386])&&G.out[276].length===1&&G.out[386].length===1&&G.out[276][0].v===386&&G.out[386][0].v===276&&G.out[276][0].w==='60'&&G.out[386][0].w==='06','dead two-cycle');
  assert(eq(add(G.out[276][0].d,G.out[386][0].d),[0,0,0]),'dead walk must have zero displacement');
 }
 const unused=M.S.filter(x=>!M.coord.includes(x)); assert(unused.length===2&&unused[1]===unused[0]+1,'lattice coordinates not unimodular');
 for(const r of M.cut){const p=walk(G,r.u,r.word);assert(p.u===r.u&&p.n===r.n&&eq(p.d,r.d)&&p.p.every(v=>v>0&&v<G.T&&G.live.has(v)),'invalid circuit cut');}
 for(let i=0;i<6;i++){
  const r=M.units[i], d=Array.from({length:3},(_,j)=> j===i%3?(i<3?1:-1):0),p=walk(G,1,r.word);
  assert(eq(r.d,d)&&p.u===1&&eq(p.d,d)&&p.n===r.n&&p.n<=9&&M.cut.some(x=>x.u===1&&x.word===r.word),'missing unit bound');
 }
 const base=walk(G,0,M.base);assert(base.u===G.T&&base.n===M.baseN&&base.n<=3&&eq(base.d,M.baseD)&&eq(base.d,[-1,0,0])&&base.p[1]===1,'base must enter hub');
 const H=vertices(M.cut);assert(H.size===M.V.length&&M.V.every(({q,den})=>H.has(key([...q,den]))),'polar vertices mismatch');
 for(const x of M.V)potential(G,x);
 const m=G.T-1-G.dead.length;
 const err=[18*(m+1),base.n+6*R+9*(6*m+12*R+1)];assert(Math.max(...err)<=60000,'unified error');
 const ex=M.example,common=M.V.reduce((s,v)=>s*v.den/gcd(s,v.den),1),value=Math.max(...M.V.map(({q,den})=>common/den*dot(q,ex.z)));
 assert(value*ex.value[1]===common*ex.value[0]&&gcd(...ex.value)===1&&ex.value[1]===Math.max(...M.V.map(v=>v.den)),'example slope');
 assert(ex.profile.reduce((x,y)=>x+y,0)===0&&ex.profile.reduce((x,y,i)=>x+y*M.S[i],0)===0&&eq(M.coord.map(x=>ex.profile[M.S.indexOf(x)]),ex.z),'example full profile');
 let geometries=0;
 for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++){
  const t=M.base.split(' '),j=base.p.indexOf(1),tokens=[...t.slice(0,j)],z=[a,b,c],d=[a+1,b,c];let n=base.n;
  d.forEach((v,i)=>{const j=v<0?i+3:i;tokens.push(...rep(Math.abs(v),M.units[j].word));n+=Math.abs(v)*M.units[j].n;});
  tokens.push(...t.slice(j));direct(tokens,z,n,M.S,M.coord);geometries++;
 }
 console.log(JSON.stringify({menu:M.S,states:G.T+1,edges:G.all.length,rawInternal:G.rawInside.length,liveInternal:G.inside.length,cuts:M.cut.length,vertices:H.size,largestDenominator:ex.value[1],example:ex,hubRadius:R,error:err,literalGeometries:geometries}));
}
const M=DATA.carry,S=[0,1,2,4,5],coord=[0,4,5],G=graph(S,coord),sl=potential(G,{q:[8,-16,-17],den:4,k:-4});
const a=walk(G,17,M.A),b=walk(G,17,M.B);
assert(a.u===17&&b.u===17&&eq(a.d,[2,-6,4])&&eq(b.d,[-1,-1,0])&&a.n===11&&b.n===2,'quarter carry returns');
const loop=M.A+' '+M.B+' '+M.B, p=walk(G,17,loop);
assert(p.n===15&&eq(p.d,[0,-8,4])&&p.p.slice(0,-1).every((u,i)=>sl(G.out[u].find(e=>e.w===loop.split(' ')[i]))===0),'quarter carry whole pump');
const N=m=>Math.ceil((15*m-4)/4);
for(let m=1;m<=128;m++){
 const r=(m-1)%4+1,w=M.W[r],p=walk(G,0,w),i=p.p.indexOf(17),t=w.split(' ');
 assert(i>=0&&p.u===G.T&&p.n===N(r)&&eq(p.d,[0,-2*r,r]),'quarter carry base');
 direct([...t.slice(0,i),...rep((m-r)/4,loop),...t.slice(i)],[0,-2*m,m],N(m),S,coord);
}
console.log(JSON.stringify({quarterCarryMenu:S,wholePump:[15,[0,-8,4]],baseCount:4,literalReplays:128}));
