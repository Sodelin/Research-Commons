// Node verify.js. Exact replay for the second exposed five-offset cone.
// Row sweep adapted from Downard and Dot's exact fractional-ray packet, 72111761.
const assert=(x,m)=>{if(!x)throw Error(m)};
const eq=(a,b)=>String(a)===String(b);
const add=(a,b)=>a.map((v,j)=>v+b[j]);
const scale=(n,a)=>a.map(v=>n*v);
const U=[-3,0,-1],A=[-2,0,-1],B=[-1,0,0],D=[-1,1,-1];
function graph(){
 const labels=[-1,0,1,2,3,4],todo=[[Array(4).fill(0),[]]],ids=new Map([[JSON.stringify(todo[0]),0]]);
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
    if(q&&q===r){if(ps.length===1)terminal.push([u,49,a,b]);continue;}
    ps=ps.filter(p=>p!==q&&p!==r);ps.push([q?q[0]:a,r?r[1]:b]);
   }
   if(next[0]!==0&&next[0]!==3)continue;
   raw.push([u,state(next.slice(1),ps.map(([x,y])=>[x-1,y-1])),a,b]);
  }
 }
 assert(todo.length===49,'state count');
 const h=[0,-2,2,6,-6,0,4,-8,-4,2,-10,-6,-2,2,6,-4,4,-6,-2,0,8,2,6,-2,0,2,-6,0,-6,-4,6,-2,4,-4,-2,0,0,-8,-6,4,4,-10,-2,8,0,4,-2,8,-2,-6];
 assert(h[0]===0&&h[49]===-6,'endpoints');
 const E=[...raw,...terminal].map(([u,v,a,b])=>{
  const d=[0,3,4].map(j=>+(a===j)-+(b===j)), n=+(a>=0);
  return {u,v,d,n,s:2*n+6*d[0]-2*d[1]-4*d[2]+h[u]-h[v],w:a<0?'s':String(a)+b};
 });
 assert(E.length===217&&E.every(e=>e.s>=0),'global dual');
 return E
}
function verify(){
 const E=graph(),out=Array.from({length:50},(_,u)=>E.filter(e=>e.u===u&&e.s===0));
 function summary(p){return {d:p.reduce((x,e)=>add(x,e.d),[0,0,0]),w:p.map(e=>e.w).join(' ')}}
 const paths=[],cir=[];
 function singlePath(u,vis,p){
  if(u===49){paths.push(summary(p));return}
  for(const e of out[u])if(!vis.has(e.v))singlePath(e.v,new Set([...vis,e.v]),[...p,e]);
 }
 function singleCircuit(start,u,vis,p){
  for(const e of out[u]){
   if(e.v===start)cir.push(summary([...p,e]));
   else if(e.v>start&&e.v<49&&!vis.has(e.v))singleCircuit(start,e.v,new Set([...vis,e.v]),[...p,e]);
  }
 }
 singlePath(0,new Set([0]),[]);
 for(let u=1;u<49;u++)singleCircuit(u,u,new Set([u]),[]);
 assert(paths.length===1&&paths[0].w==='14 10 10 10'&&eq(paths[0].d,U),'unique tight base');
 const coeff=([x,y,z])=>[-z-y,2*z+y-x,y];
 assert(cir.length===14&&cir.every(e=>coeff(e.d).every(x=>Number.isInteger(x)&&x>=0)),'tight cycles generate nonnegative basis');
 const aw=['20','04','10','10'],bw=['40','12','14','s'],dw=['30','14','s'];
 function sweep(src,tokens,dst,d,n){
  const p=[];for(const w of tokens){const e=out[src].find(e=>e.w===w);assert(e,'pump must be tight');p.push(e);src=e.v}
  assert(src===dst&&eq(summary(p).d,d)&&p.reduce((s,e)=>s+e.n,0)===n,'pump template');
 }
 sweep(0,['14','10'],2,[-1,0,-1],2);sweep(2,['10'],1,[-1,0,0],1);sweep(1,['10'],49,[-1,0,0],1);
 sweep(1,aw,1,A,4);sweep(2,bw,2,B,3);sweep(2,dw,2,D,2);
 const reps=(n,w)=>Array.from({length:n},()=>w).flat();
 function literal(nA,nB,nD){return ['14','10',...reps(nB,bw),...reps(nD,dw),'10',...reps(nA,aw),'10']}
 function direct(tokens,target,n){
  const U=new Map(),V=new Map(),rows=new Set(),profile=[0,0,0,0,0];
  for(const [r,ab] of tokens.entries())if(ab!=='s'){
   const [a,b]=Array.from(ab,Number);assert(a!==b&&!U.has(r+a)&&!V.has(r+b),'column degree');
   U.set(r+a,r);V.set(r+b,r);rows.add(r);profile[a]++;profile[b]--;
  }
  const to=new Map();for(const [c,r] of U){assert(V.has(c),'unmatched column');to.set(r,V.get(c))}
  const start=rows.values().next().value,seen=new Set();let r=start;
  while(!seen.has(r)){assert(to.has(r),'invalid successor');seen.add(r);r=to.get(r)}
  assert(r===start&&seen.size===rows.size,'not exactly one cycle');
  assert(eq([profile[0],profile[3],profile[4]],target)&&rows.size===n,'literal profile or length');
 }
 let count=0;
 for(let a=0;a<=20;a++)for(let b=0;b<=20;b++)for(let d=0;d<=20;d++){
  const z=add(U,add(scale(a,A),add(scale(b,B),scale(d,D))));
  const n=4+4*a+3*b+2*d;
  assert(n===-3*z[0]+z[1]+2*z[2]-3,'dual equality');
  direct(literal(a,b,d),z,n);count++;
 }
 console.log(JSON.stringify({edges:E.length,zeroSlackEdges:out.flat().length,simpleStartTerminal:paths.length,simpleInternalCircuits:cir.length,literalGeometryReplays:count}));
}
if (require.main===module) verify();
module.exports={graph};
