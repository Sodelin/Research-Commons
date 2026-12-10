// Node symmetric.js: exact centered-triple ray in the full consecutive-five menu.
const assert=(p,m)=>{if(!p)throw Error(m)},add=(a,b)=>a.map((v,i)=>v+b[i]),eq=(a,b)=>String(a)===String(b);
const labels=[-1,0,1,2,3,4],F=[[Array(4).fill(0),[]]],ids=new Map([[JSON.stringify(F[0]),0]]),E=[],Z=[];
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
 if(d[0]!==0&&d[0]!==3)continue;E.push([u,id(d.slice(1),p.map(([x,y])=>[x-1,y-1])),a,b]);
}
const T=F.length,edges=[...E,...Z.map(([u,a,b])=>[u,T,a,b])].map(([u,v,a,b])=>({u,v,w:a<0?'s':String(a)+b,n:+(a>=0),d:[0,3,4].map(j=>+(a===j)-+(b===j))})),out=Array.from({length:T+1},()=>[]);
for(const e of edges)out[e.u].push(e);
assert(T===49&&edges.length===217,'wrong consecutive sweep');
const cost=e=>e.n+3*e.d[0]-4*e.d[1]-5*e.d[2],h=out.map(()=>Infinity);h[0]=0;
for(let i=0;i<T;i++){let ch=false;for(const e of edges){const b=h[e.u]+cost(e);if(b<h[e.v]){h[e.v]=b;ch=true;}}if(!ch)break;}
assert(h[0]===0&&h[T]===-2&&edges.every(e=>cost(e)+h[e.u]-h[e.v]>=0),'invalid affine bound');
function walk(u,w){let d=[0,0,0],n=0;const v=[u];for(const s of w){const e=out[u].find(e=>e.w===s);assert(e,'unknown transition');u=e.v;n+=e.n;d=add(d,e.d);v.push(u);}return {u,d,n,v};}
const base=['32','12'],pump='42 02 14 s 30'.split(' '),A=walk(0,base),B=walk(8,pump);
assert(A.u===T&&A.v[1]===8&&A.n===2&&eq(A.d,[0,1,0])&&B.u===8&&B.n===4&&eq(B.d,[0,1,0]),'bad base or pump');
for(let m=1;m<=128;m++){
 const w=['32',...Array.from({length:m-1},()=>pump).flat(),'12'],P=new Map(),Q=new Map(),rows=new Set(),profile=Array(5).fill(0);
 for(const [r,t] of w.entries())if(t!=='s'){const [a,b]=Array.from(t,Number);assert(!P.has(r+a)&&!Q.has(r+b)&&a!==b,'literal column');P.set(r+a,r);Q.set(r+b,r);rows.add(r);profile[a]++;profile[b]--;}
 const f=new Map;for(const [c,r] of P){assert(Q.has(c),'unmatched column');f.set(r,Q.get(c));}
 const u=rows.values().next().value,S=new Set;let r=u;
 while(!S.has(r)){assert(f.has(r),'invalid row');S.add(r);r=f.get(r);}
 assert(r===u&&S.size===rows.size&&rows.size===4*m-2&&eq(profile,[0,m,-2*m,m,0]),'not exact literal symmetric cycle');
}
console.log(JSON.stringify({verifiedTransitions:edges.length,literalSymmetricRayCycles:128,affineIntercept:h[T]}));
