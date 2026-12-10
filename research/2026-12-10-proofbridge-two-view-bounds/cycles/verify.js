// Five-offset translated-cone certificate. Node verify.js; no packages.
// Sweep construction follows Nolan Downard and Dot, Research Commons 72111761,
// research/2026-12-10-proofbridge-exact-fractional-ray/verify.js.
const assert=(x,m)=>{if(!x)throw Error(m)};
const eq=(a,b)=>String(a)===String(b);
const add=(a,b)=>a.map((v,j)=>v+b[j]);
const sub=(a,b)=>a.map((v,j)=>v-b[j]);
const scale=(n,a)=>a.map(v=>n*v);
const [A,B,C]=[[-2,0,-1],[-1,0,0],[-1,-2,1]];
const base=[[-3,0,-1],[-2,-1,0]];
function coeff([x,y,z]){const c=-y/2,a=c-z;return [a,-x-2*a-c,c]}
function graph(){
 const labels=[-1,0,1,2,3,4],todo=[[Array(4).fill(0),[]]],ids=new Map([[JSON.stringify(todo[0]),0]]);
 const raw=[],terminal=[];
 function state(occ,paths){paths.sort((x,y)=>x[0]-y[0]);const key=JSON.stringify([occ,paths]);if(!ids.has(key)){ids.set(key,todo.length);todo.push([occ,paths]);}return ids.get(key)}
 for(let u=0;u<todo.length;u++){
  const [occ,paths]=todo[u];
  for(const a of labels)for(const b of labels){
   if(a<0?b>=0:(b<0||a===b))continue;
   const next=[...occ,0];
   let ps=paths.map(p=>[...p]);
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
 const h=[0,-2,2,6,-6,0,5,-7,-3,2,-10,-6,-2,2,5,-4,4,-6,-2,-1,8,0,7,-3,0,2,-6,1,-8,-5,6,-3,5,-4,-2,0,0,-8,-7,3,3,-10,-4,10,0,2,-3,7,-5,-6];
 const E=[...raw,...terminal].map(([u,v,a,b])=>{
  const d=[0,3,4].map(j=>+(a===j)-+(b===j)), n=+(a>=0);
  return {u,v,d,n,s:2*n+6*d[0]-d[1]-4*d[2]+h[u]-h[v],w:a<0?'s':String(a)+b};
 });
 assert(E.length===217&&E.every(e=>e.s>=0),'global dual');
 return E
}
const E=graph(),out=Array.from({length:50},(_,u)=>E.filter(e=>e.u===u&&e.s<=1));
function summary(p){return {s:p.reduce((s,e)=>s+e.s,0),n:p.reduce((s,e)=>s+e.n,0),d:p.reduce((x,e)=>add(x,e.d),[0,0,0]),v:[p[0].u,...p.map(e=>e.v)],w:p.map(e=>e.w).join(' ')}}
const walks=[],cir=[];
function simplePath(u,s,vis,p){
 if(u===49){walks.push(summary(p));return}
 for(const e of out[u])if(s+e.s<=1&&!vis.has(e.v))simplePath(e.v,s+e.s,new Set([...vis,e.v]),[...p,e]);
}
function simpleCircuit(start,u,s,vis,p){
 for(const e of out[u])if(s+e.s<=1){
  if(e.v===start)cir.push(summary([...p,e]));
  else if(e.v>start&&e.v<49&&!vis.has(e.v))simpleCircuit(start,e.v,s+e.s,new Set([...vis,e.v]),[...p,e]);
 }
}
simplePath(0,0,new Set([0]),[]);
for(let u=1;u<49;u++)simpleCircuit(u,u,0,new Set([u]),[]);
const w0=walks.filter(w=>w.s===0),w1=walks.filter(w=>w.s===1);
const c0=cir.filter(w=>w.s===0),c1=cir.filter(w=>w.s===1);
assert(w0.length===1&&w0[0].w==='14 10 10 10'&&eq(w0[0].d,base[0]),'unique tight start/terminal path');
assert(w1.length===5&&c0.length===10&&c1.length===21,'exhaustive low-slack census');
assert(c0.every(w=>[A,B,scale(2,B),add(A,B),C].some(d=>eq(d,w.d))),'tight cycle types');
const roots=new Set([0,1,2,3,4,49]),meets=w=>w.v.some(v=>roots.has(v));
assert(c0.filter(w=>coeff(w.d)[1]===0&&meets(w)).length===1,'zero-B component count');
assert(c0.filter(w=>coeff(w.d)[1]===0&&meets(w)).every(w=>eq(w.d,A)&&w.v.every(v=>roots.has(v))),'zero-B component closed');
assert(w1.every(w=>coeff(sub(w.d,base[1])).every(Number.isInteger)&&coeff(sub(w.d,base[1]))[1]>=0),'odd paths cannot have negative B');
assert(w1.filter(w=>coeff(sub(w.d,base[1]))[1]===0).length===1&&w1.filter(w=>coeff(sub(w.d,base[1]))[1]===0).every(w=>eq(w.d,base[1])&&w.v.every(v=>roots.has(v))),'odd zero-B path');
const relative=w=>coeff(sub(add(base[0],w.d),base[1]));
assert(c1.every(w=>relative(w).every(Number.isInteger)&&relative(w)[1]>=0),'one-slack cycles cannot have negative B');
assert(c1.filter(w=>relative(w)[1]===0&&meets(w)).length===1,'odd zero-B excursion count');
assert(c1.filter(w=>relative(w)[1]===0&&meets(w)).every(w=>relative(w)[2]===0&&w.v.every(v=>roots.has(v))),'odd zero-B excursion remains in component');
const aw=['20','04','10','10'],ap=['40','14','10','24'],cw=['13','23','40','12'],bw=['40','12','14','s'];
const reps=(n,w)=>Array.from({length:n},()=>w).flat();
function literal(t,a,b,c){
 const beginning=t?['13']:['14','10'];
 if(!b&&c)return [...beginning,'40','12',...reps(c-1,cw),'13','24',...reps(a,ap),'40','13','10'];
 const bpart=b?['40','12',...reps(c,cw),'14','s',...reps(b-1,bw)]:[];
 return [...beginning,...bpart,'10',...reps(a,aw),'10'];
}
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
 assert(eq([profile[0],profile[3],profile[4]],target)&&rows.size===n,'literal displacement or length');
}
function stateWord(start,tokens,finish,d,n,s){
 let u=start, v=[0,0,0], cost=0, slack=0;
 for(const w of tokens){const e=E.find(x=>x.u===u&&x.w===w);assert(e,'missing step');u=e.v;v=add(v,e.d);cost+=e.n;slack+=e.s;}
 assert(u===finish&&eq(v,d)&&cost===n&&slack===s,'template state, displacement, cost or slack');
}
stateWord(1,aw,1,A,4,0);stateWord(14,ap,14,A,4,0);stateWord(15,cw,15,C,4,0);stateWord(2,bw,2,B,3,0);
for(let t=0;t<2;t++)for(const [a,b,c] of [[0,0,0],[0,1,1],[0,0,1]]){
 const z=add(base[t],add(scale(a,A),add(scale(b,B),scale(c,C))));
 const extra=+(!b&&!!c);
 stateWord(0,literal(t,a,b,c),49,z,4-t+4*a+3*b+4*c+extra,t+2*extra);
}
let checked=0;
for(let t=0;t<2;t++)for(let a=0;a<=18;a++)for(let b=0;b<=18;b++)for(let c=0;c<=18;c++){
 const z=add(base[t],add(scale(a,A),add(scale(b,B),scale(c,C))));
 const n=4-t+4*a+3*b+4*c+ +(!b&&!!c);
 direct(literal(t,a,b,c),z,n);checked++;
}
console.log(JSON.stringify({edges:E.length,simpleStartTerminal:[w0.length,w1.length],simpleInternalCircuits:[c0.length,c1.length],literalGeometryReplays:checked}));
