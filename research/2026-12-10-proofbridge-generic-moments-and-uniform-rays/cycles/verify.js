// Node verify.js: exact finite hypotheses of the constructive common-period bound.
const {cuts,V}=require('./fan.json'),assert=(x,m)=>{if(!x)throw Error(m)};
const key=x=>String(x), eq=(a,b)=>key(a)===key(b);
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2],cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const add=(a,b)=>a.map((v,i)=>v+b[i]),scale=(n,a)=>a.map(x=>n*x),rep=(n,w)=>Array.from({length:n},()=>w.split(' ')).flat();
function graph(){
 const labels=[-1,0,1,2,3,4],todo=[[Array(4).fill(0),[]]],ids=new Map([[JSON.stringify(todo[0]),0]]),raw=[],terminal=[];
 function state(d,p){p.sort((x,y)=>x[0]-y[0]);const k=JSON.stringify([d,p]);if(!ids.has(k)){ids.set(k,todo.length);todo.push([d,p]);}return ids.get(k)}
 for(let u=0;u<todo.length;u++)for(const a of labels)for(const b of labels){
  if(a<0?b>=0:(b<0||a===b))continue;
  const d=[...todo[u][0],0];let p=todo[u][1].map(v=>v.slice());
  if(a>=0){
   if(d[a]&1||d[b]&2)continue;d[a]|=1;d[b]|=2;
   const q=p.find(x=>x[1]===a),r=p.find(x=>x[0]===b);
   if(q&&q===r){if(p.length===1)terminal.push([u,a,b]);continue;}
   p=p.filter(x=>x!==q&&x!==r);p.push([q?q[0]:a,r?r[1]:b]);
  }
  if(d[0]!==0&&d[0]!==3)continue;
  raw.push([u,state(d.slice(1),p.map(([x,y])=>[x-1,y-1])),a,b]);
 }
 const T=todo.length,E=[...raw,...terminal.map(([u,a,b])=>[u,T,a,b])].map(([u,v,a,b])=>({u,v,w:a<0?'s':String(a)+b,n:+(a>=0),d:[0,3,4].map(j=>+(a===j)-+(b===j))}));
 const out=Array.from({length:T+1},()=>[]);for(const e of E)out[e.u].push(e);return{T,E,out};
}
const G=graph(),inside=G.E.filter(e=>e.u>0&&e.v<G.T);
assert(G.T===49&&G.E.length===217&&inside.length===168,'unexpected sweep');
assert(G.E.every(e=>e.d.every(x=>Math.abs(x)<=1)&&e.d.reduce((s,x)=>s+Math.abs(x),0)<=2),'weight bounds');
function radius(back){
 const A=G.out.map(()=>[]);for(const e of inside)if(back)A[e.v].push(e.u);else A[e.u].push(e.v);
 const Q=[6],D=new Map([[6,0]]);for(const u of Q)for(const v of A[u])if(!D.has(v)){D.set(v,D.get(u)+1);Q.push(v);}
 assert(D.size===48,'hub reachability');return Math.max(...D.values());
}
const radii=[radius(false),radius(true)];assert(eq(radii,[5,6]),'hub radii');
function walk(u,w){let d=[0,0,0],n=0;const p=[u];for(const s of w.split(' ')){const e=G.out[u].find(e=>e.w===s);assert(e,'unknown transition');u=e.v;n+=e.n;d=add(d,e.d);p.push(u);}return {u,d,n,p};}
const units=['21 41 s 04','42 10 13 s 30 04','42 10 s 02 30 04','21 23 40 s 04','42 10 42 02 13 s 30 04','21 24 20 41 s 04'];
const costs=units.map((w,i)=>{
 const r=walk(6,w),d=[0,0,0];d[Math.floor(i/2)]=i%2?-1:1;
 assert(r.u===6&&r.n<=7&&eq(r.d,d),'bad signed unit loop');return r.n;
});
const base=walk(0,'24 41 s 12');assert(base.u===49&&eq(base.d,[0,0,0])&&base.n===3&&base.p[1]===6,'bad zero-profile hub base');
for(const c of cuts){const q=walk(c.u,c.w);assert(q.u===c.u&&q.n===c.n&&eq(q.d,c.d)&&q.p.every(x=>x>0&&x<G.T),'bad literal cutting circuit');}
for(const d of [[1,0,0],[1,0,1],[0,-1,1]])for(const s of [-1,1])assert(cuts.some(c=>eq(c.d,scale(s,d))),'missing boxing circuit');
const found=new Map();
for(let i=0;i<cuts.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
 const [a,b,c]=[cuts[i],cuts[j],cuts[k]],h=cross(b.d,c.d),g=cross(c.d,a.d),l=cross(a.d,b.d);
 let den=dot(a.d,h);if(!den)continue;
 let q=h.map((v,i)=>v*a.n+g[i]*b.n+l[i]*c.n);
 if(den<0){den=-den;q=q.map(x=>-x);}
 if(cuts.some(e=>dot(q,e.d)>den*e.n))continue;
 const r=q.reduce((s,v)=>gcd(s,v),den);q=q.map(v=>v/r);den/=r;found.set(key([...q,den]),1);
}
assert(found.size===22&&V.length===22&&new Set(V.map(({q,den})=>key([...q,den]))).size===22&&V.every(({q,den})=>found.has(key([...q,den]))&&(den===1||den===2)),'bad fan');
for(const {q,den,k} of V){
 const W=e=>den*e.n-dot(q,e.d),h=G.out.map(()=>Infinity);h[0]=0;
 for(let i=0;i<G.T;i++){let ch=false;for(const e of G.E){const x=h[e.u]+W(e);if(x<h[e.v]){h[e.v]=x;ch=true;}}if(!ch)break;}
 assert(h.every(Number.isFinite)&&h[0]===0&&h[49]===k&&G.E.every(e=>W(e)+h[e.u]-h[e.v]>=0),'bad polar vertex potential');
}
function literal(w,z){
 const plus=new Map(),minus=new Map(),p=Array(5).fill(0),rows=[];
 for(const [r,t] of w.entries())if(t!=='s'){const [a,b]=Array.from(t,Number);assert(!plus.has(r+a)&&!minus.has(r+b)&&a!==b,'incorrect literal incidence');plus.set(r+a,r);minus.set(r+b,r);p[a]++;p[b]--;rows.push(r);}
 const f=new Map;for(const [c,r] of plus){assert(minus.has(c),'unmatched column');f.set(r,minus.get(c));}
 const s=rows[0],seen=new Set;let r=s;while(!seen.has(r)){assert(f.has(r),'bad permutation');seen.add(r);r=f.get(r);}assert(r===s&&seen.size===rows.length&&eq([p[0],p[3],p[4]],z),'incorrect cycle');
}
let geometry=0;
for(let i=-2;i<=2;i++)for(let j=-2;j<=2;j++)for(let k=-2;k<=2;k++){
 const z=[i,j,k],w=['24'];z.forEach((x,a)=>w.push(...rep(Math.abs(x),units[2*a+(x<0?1:0)])));w.push('41','s','12');literal(w,z);geometry++;
}
const M=48n,D=2n,unit=BigInt(Math.max(...costs)),link=BigInt(3*(radii[0]+radii[1]));
const Cdown=unit*2n*BigInt(G.T),Cup=BigInt(base.n)+link+unit*(6n*M+2n*link),C=Cup>Cdown?Cup:Cdown;
const gMax=Array.from({length:Number(M)},(_,i)=>(2n*BigInt(i+1)+1n)**3n).reduce((a,b)=>a+b,0n),delta=16n*M**4n,gamma=16n*M**3n,b0=BigInt(G.T)+BigInt(G.T-1)*M;
const beta=b0+gMax*(delta-1n)*M,transient=1n+gamma*D*(C+beta);
assert(C===2514n&&b0===2353n&&delta===84934656n&&transient===166312037139148624232449n,'unexpected concrete bound');
console.log(JSON.stringify({states:G.T+1,edges:G.E.length,internal:inside.length,checkedPolarVertices:V.length,denominator:Number(D),uniformError:String(C),literalHubGeometries:geometry,generatorCountBound:String(gMax),minorBound:String(delta),smallBaseBound:String(b0),augmentedBaseBound:String(beta),sharedTransient:String(transient),sharedPeriod:'2*lcm(1,...,84934656)'}));
