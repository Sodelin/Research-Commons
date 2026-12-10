// T-menu second quarter ray; graph/LP helpers adapted from Downard–Dot 10a8b962.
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
const menu=[0,1,2,4,5],coord=[0,4,5];
const G=graph(menu,coord),slack=potential(G,[8,-16,-17],4,-4);
assert(G.T===221&&G.all.length===909,'the T graph');
const bases=['54 s 24 s 21','24 21 24 20 51 54 04','24 21 24 20 51 24 04 50 54 24 01','24 21 24 20 24 50 21 04 54 51 24 04 51 24'];
const A='24 50 21 04 54 51 24 04 51 s 24 01',B='24 20',pump=A+' '+B+' '+B;
const used=new Map();
function checked(u,w){
 const p=walk(G,u,w);
 w.split(' ').forEach((label,i)=>{
   const s=p.p[i],e=G.out[s].find(x=>x.w===label);
   used.set(s+':'+label,[e.u,e.v,label==='s'?100:Number(label),e.n,...e.d]);
 });
 return p;
}
const pa=checked(17,A),pb=checked(17,B);
assert(pa.u===17&&pa.n===11&&eq(pa.d,[2,-6,4]),'A');
assert(pb.u===17&&pb.n===2&&eq(pb.d,[-1,-1,0]),'B');
assert(eq(add(pa.d,scale(2,pb.d)),[0,-8,4]),'pump displacement');
for(const [u,w,p] of [[17,A,pa],[17,B,pb]])w.split(' ').forEach((e,i)=>{
  assert(slack(G.out[p.p[i]].find(x=>x.w===e))===0,'tight pump');
});
const opt=m=>Math.ceil((15*m-4)/4);
const baseData=bases.map((w,k)=>{
 const m=k+1,p=checked(0,w);
 assert(p.u===G.T&&p.n===opt(m)&&eq(p.d,[0,-2*m,m]),'base');
 const i=p.p.indexOf(17);assert(i>=0,'base lacks anchor');
 const tokens=w.split(' ');
 return [tokens.slice(0,i),tokens.slice(i)];
});
for(let m=1;m<=128;m++){
 const i=(m-1)%4,t=(m-(i+1))/4,[left,right]=baseData[i];
 direct([...left,...rep(t,pump),...right],[0,-2*m,m],opt(m),menu,coord);
}
if(process.argv.includes('--emit')){
 const enc=e=>e==='s'?100:Number(e);
 console.log(JSON.stringify({edges:[...used.values()],baseData:baseData.map(p=>p.map(w=>w.map(enc))),A:A.split(' ').map(enc),B:B.split(' ').map(enc)}));
}else console.log(JSON.stringify({states:G.T+1,edges:G.all.length,templateEdges:used.size,literalRays:128,baseRows:bases.map((_,i)=>opt(i+1))}));
