// Node verify.js. Exhaustive finite certificate for a smaller shared period/transient.
const {cuts,V}=require('./fan.json'),assert=(x,m)=>{if(!x)throw Error(m)};
const key=x=>String(x),eq=(a,b)=>key(a)===key(b);
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2],cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),gall=a=>a.reduce((s,x)=>gcd(s,x),0),lcm=(a,b)=>a*b/gcd(a,b);
const add=(a,b)=>a.map((v,i)=>v+b[i]),scale=(n,a)=>a.map(v=>n*v),neg=a=>scale(-1,a);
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
  if(d[0]!==0&&d[0]!==3)continue;raw.push([u,state(d.slice(1),p.map(([x,y])=>[x-1,y-1])),a,b]);
 }
 const T=todo.length,E=[...raw,...terminal.map(([u,a,b])=>[u,T,a,b])].map(([u,v,a,b])=>({u,v,w:a<0?'s':String(a)+b,n:+(a>=0),d:[0,3,4].map(j=>+(a===j)-+(b===j))}));
 const out=Array.from({length:T+1},()=>[]);for(const e of E)out[e.u].push(e);return{T,E,out,inside:E.filter(e=>e.u>0&&e.v<T)};
}
const G=graph();assert(G.T===49&&G.E.length===217&&G.inside.length===168,'unexpected graph');
function walk(u,w){let d=[0,0,0],n=0;const p=[u];for(const s of w.split(' ')){const e=G.out[u].find(e=>e.w===s);assert(e,'unknown step');u=e.v;n+=e.n;d=add(d,e.d);p.push(u);}return {u,d,n,p};}
for(const c of cuts){const q=walk(c.u,c.w);assert(q.u===c.u&&q.n===c.n&&eq(q.d,c.d)&&q.p.every(x=>x>0&&x<G.T),'bad cutting circuit');}
for(const d of [[1,0,0],[1,0,1],[0,-1,1]])for(const s of [-1,1])assert(cuts.some(c=>eq(c.d,scale(s,d))),'unbounded polar');
const found=new Set;for(let i=0;i<cuts.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
 const [a,b,c]=[cuts[i],cuts[j],cuts[k]],h=cross(b.d,c.d),g=cross(c.d,a.d),l=cross(a.d,b.d);
 let den=dot(a.d,h);if(!den)continue;
 let q=h.map((v,i)=>v*a.n+g[i]*b.n+l[i]*c.n);
 if(den<0){den=-den;q=q.map(x=>-x);}
 if(cuts.some(e=>dot(q,e.d)>den*e.n))continue;
 const r=q.reduce((s,v)=>gcd(s,v),den);
 found.add(key([...q.map(v=>v/r),den/r]));
}
assert(found.size===22&&new Set(V.map(({q,den})=>key([...q,den]))).size===22&&V.every(({q,den})=>found.has(key([...q,den]))),'fan mismatch');
const unitWords=['21 41 s 04','42 10 13 s 30 04','42 10 s 02 30 04','21 23 40 s 04','42 10 42 02 13 s 30 04','21 24 20 41 s 04'];
const units=unitWords.map((w,i)=>{const p=walk(6,w),d=[0,0,0];d[Math.floor(i/2)]=i%2?-1:1;assert(p.u===6&&eq(p.d,d),'invalid signed unit word');return p;});
const base=walk(0,'24 41 s 12');assert(base.u===49&&base.p.includes(6)&&eq(base.d,[0,0,0]),'invalid neutral hub base');
// Each shortest-path metric entry also carries the actual displacement and actual slack of one path.
function connect(weight,back){
 const a=G.out.map(()=>[]),t=G.out.map(()=>null),seen=new Set;
 for(const e of G.inside)a[back?e.v:e.u].push(e);
 t[6]={score:0,s:0,d:[0,0,0]};
 for(let i=0;i<48;i++){
  let u=-1;for(let v=1;v<49;v++)if(!seen.has(v)&&t[v]&&(u<0||t[v].score<t[u].score))u=v;
  assert(u>=1,'hub cannot reach an internal state');seen.add(u);
  for(const e of a[u]){
   const v=back?e.u:e.v,score=t[u].score+weight(e);
   if(!t[v]||t[v].score>score)t[v]={score,s:t[u].s+e.s,d:add(t[u].d,e.d)};
  }
 }
 return t;
}
function shape(C){
 const k=C.length;
 if(k===0)return {delta:1,cof:1,exp:1,coeff:r=>eq(r,[0,0,0])?[]:null};
 const a=C[0];
 if(k===1){
  const j=a.findIndex(x=>x),d=a[j],s=Math.sign(d);
  return {delta:Math.max(...a.map(Math.abs)),cof:Math.max(...a.map((x,i)=>a.slice(i+1).reduce((u,y)=>Math.max(u,Math.abs(x)+Math.abs(y)),0))),exp:gall(a),
   coeff:r=>a.every((x,i)=>d*r[i]===r[j]*x)&&r[j]*s>=0&&r[j]*s<Math.abs(d)?[r[j]*s]:null};
 }
 const b=C[1],w=cross(a,b);
 if(k===2){
  const j=w.findIndex(x=>x);if(j<0)return null;
  const p=(j+1)%3,l=(j+2)%3,d=w[j],s=Math.sign(d);
  return {delta:Math.max(...w.map(Math.abs)),cof:w.reduce((u,x)=>u+Math.abs(x),0),
   exp:gall(w)/gall([...a,...b]), coeff:r=>{
    const x=s*(r[p]*b[l]-r[l]*b[p]),y=s*(a[p]*r[l]-a[l]*r[p]);
    return dot(w,r)===0&&x>=0&&x<Math.abs(d)&&y>=0&&y<Math.abs(d)?[x,y]:null;
   }};
 }
 const c=C[2],d=dot(w,c);if(!d)return null;
 const qs=[cross(b,c),cross(c,a),w],s=Math.sign(d),m=Math.abs(d);
 return {delta:m,cof:Math.max(...qs.map(w=>w.reduce((u,x)=>u+Math.abs(x),0))),
  exp:m/gall(qs.flat()), coeff:r=>{const U=qs.map(q=>s*dot(q,r));return U.every(x=>x>=0&&x<m)?U:null;}};
}
const log=[];
for(const {q,den:den,k} of V){
 const W=e=>den*e.n-dot(q,e.d),h=G.out.map(()=>Infinity);h[0]=0;
 for(let i=0;i<G.T;i++){let ch=false;for(const e of G.E){const y=h[e.u]+W(e);if(y<h[e.v]){h[e.v]=y;ch=true;}}if(!ch)break;}
 assert(h[0]===0&&h[G.T]===k&&h.every(Number.isFinite),'potential endpoints');
 for(const e of G.E){e.s=W(e)+h[e.u]-h[e.v];assert(e.s>=0,'negative slack');}
 const us=units.map(p=>den*p.n-dot(q,p.d)),L=d=>d.reduce((s,x,i)=>s+Math.abs(x)*us[2*i+(x<0?1:0)],0);
 const metric=e=>e.s+L(neg(e.d)),go=connect(metric,false),back=connect(metric,true);
 const tight=G.out.map(a=>a.filter(e=>e.s===0&&e.v<G.T));
 const vec=new Map;let cycleCount=0;
 function circ(start,u,path,seen){
  for(const e of tight[u])if(e.v===start){
   cycleCount++;
   const P=[...path,e],d=P.reduce((s,e)=>add(s,e.d),[0,0,0]);
   if(eq(d,[0,0,0])){assert(P.every(e=>e.n===0),'zero-displacement tight circuit costs something');continue;}
   for(const {u} of P){
    const g=go[u],b=back[u],score=g.score+b.score,idx=key(d);
    if(!vec.has(idx)||score<vec.get(idx).score)vec.set(idx,{d,score,connS:g.s+b.s,connD:add(g.d,b.d)});
   }
  }else if(e.v>start&&!seen.has(e.v)){seen.add(e.v);circ(start,e.v,[...path,e],seen);seen.delete(e.v);}
 }
 for(let u=1;u<49;u++)circ(u,u,[],new Set([u]));
 const all=[...vec.values()],width=Math.max(...all.flatMap(c=>c.d.map(Math.abs))),baseS=den*base.n-k;
 let p=den,delta=1,gamma=1,sigma=0,bases=0,points=0;
 function consider(C){
  const S=shape(C.map(x=>x.d));if(!S)return false;
  bases++;p=lcm(p,S.exp);delta=Math.max(delta,S.delta);gamma=Math.max(gamma,S.cof);
  const d=C.reduce((u,x)=>add(u,x.connD),[0,0,0]),s=C.reduce((u,x)=>u+x.connS,baseS);
  const lo=[0,1,2].map(i=>C.reduce((a,c)=>a+Math.min(0,c.d[i]),0)),hi=[0,1,2].map(i=>C.reduce((a,c)=>a+Math.max(0,c.d[i]),0));
  for(let x=lo[0];x<=hi[0];x++)for(let y=lo[1];y<=hi[1];y++)for(let z=lo[2];z<=hi[2];z++){
   const r=[x,y,z];if(S.coeff(r)===null)continue;
   points++;sigma=Math.max(sigma,s+L(add(r,neg(d))));
  }
  return true;
 }
 consider([]);
 for(let i=0;i<all.length;i++){consider([all[i]]);for(let j=0;j<i;j++){if(!consider([all[i],all[j]]))continue;for(let k=0;k<j;k++)consider([all[i],all[j],all[k]]);}}
 assert(Number.isInteger(p)&&sigma>=baseS,'inconsistent exact bounds');
 const beta=49+48*(48+sigma)+all.length*(delta-1)*width,U=1+gamma*beta;
 log.push({q,den,k,cycleCount,vectors:all.length,bases,points,p,delta,gamma,sigma,width,beta,U});
}
const P=log.reduce((a,x)=>lcm(a,x.p),1),U=Math.max(...log.map(x=>x.U));
console.log(JSON.stringify({vertices:log.length,P,U,maxSlack:Math.max(...log.map(x=>x.sigma)),details:log},null,1));
