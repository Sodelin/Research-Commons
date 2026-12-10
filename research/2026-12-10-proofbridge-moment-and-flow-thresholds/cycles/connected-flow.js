// Check connected edge-flow certificates and construct compressed literal walks.
// Node connected-flow.js; exact BigInt counts, no dependencies.
// No exact optimizer is executed: this checks candidate witnesses and tests the
// graph-theoretic equivalence; the accompanying hand proof gives optimization.
const {graph}=require('./verify.js');
const assert=(x,m)=>{if(!x)throw Error(m)};
const same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
function balanced(E,x,vertices,start,end){
 const b=Array(vertices).fill(0n);
 for(let i=0;i<E.length;i++){assert(x[i]>=0n,'negative multiplicity');b[E[i].u]+=x[i];b[E[i].v]-=x[i]}
 return b.every((v,i)=>v===(i===start?1n:0n)-(i===end?1n:0n))
}
function connected(E,x,vertices,start){
 const weak=Array.from({length:vertices},()=>[]),used=new Set([start]);
 for(let i=0;i<E.length;i++)if(x[i]>0n){const {u,v}=E[i];used.add(u);used.add(v);weak[u].push(v);weak[v].push(u)}
 const Q=[start],S=new Set(Q);for(const u of Q)for(const v of weak[u])if(!S.has(v)){S.add(v);Q.push(v)}
 return [...used].every(v=>S.has(v))
}
function compress(E,x,vertices,start,end){
 if(!balanced(E,x,vertices,start,end)||!connected(E,x,vertices,start))return null;
 const out=Array.from({length:vertices},()=>[]);E.forEach((e,i)=>out[e.u].push(i));
 const res=x.slice(),Q=[start], incoming=new Map([[start,-1]]);
 for(const u of Q){if(u===end)break;for(const i of out[u])if(res[i]>0n&&!incoming.has(E[i].v)){incoming.set(E[i].v,i);Q.push(E[i].v)}}
 assert(incoming.has(end),'balanced connected flow must contain a directed path to end');
 const path=[];for(let u=end;u!==start;){const i=incoming.get(u);path.push(i);res[i]--;u=E[i].u}path.reverse();
 const terms=[{edge:path,vertices:[start,...path.map(i=>E[i].v)],k:1n}];
 while(res.some(x=>x>0n)){
  let u=E[res.findIndex(x=>x>0n)].u,c=[];const at=new Map();
  while(!at.has(u)){at.set(u,c.length);const i=out[u].find(i=>res[i]>0n);assert(i!==undefined,'residual circulation dead end');c.push(i);u=E[i].v}
  c=c.slice(at.get(u));const k=c.reduce((a,i)=>a===null||res[i]<a?res[i]:a,null);
  assert(k>0n,'empty or zero residual cycle');
  c.forEach(i=>res[i]-=k);terms.push({edge:c,vertices:c.map(i=>E[i].u),k});
 }
 const tree=terms.map(()=>[]),done=new Set([0]),todo=[0];
 for(const i of todo)for(let j=1;j<terms.length;j++)if(!done.has(j)){
  const v=terms[j].vertices.find(v=>terms[i].vertices.includes(v));
  if(v!==undefined){done.add(j);todo.push(j);tree[i].push([j,v])}
 }
 assert(done.size===terms.length,'component-overlap graph must be connected');
 function emit(i,v){
  const {edge,k}=terms[i];const j=i?edge.findIndex(e=>E[e].u===v):0;
  assert(j>=0,'missing splice vertex');
  const edges=[...edge.slice(j),...edge.slice(0,j)],word=[];
  for(const e of edges){for(const [q,u] of tree[i])if(u===E[e].u)word.push(...emit(q,u));word.push(e)}
  if(i===0){for(const [q,u] of tree[i])if(u===end)word.push(...emit(q,u))}
  if(k>1n)word.push({times:k-1n,edges});
  return word
 }
 return {word:emit(0,start),simpleCircuits:terms.length-1}
}
function readWord(E,word,start,end){
 const x=E.map(()=>0n);
 let u=start,n=0n,d=[0n,0n,0n],literals=0;
 function step(i,k){assert(E[i].u===u,'literal edge not joined');u=E[i].v;x[i]+=k;n+=k*BigInt(E[i].n);d=d.map((v,j)=>v+k*BigInt(E[i].d[j]));literals++;}
 for(const token of word)if(typeof token==='number')step(token,1n);else{
  assert(token.times>0n,'repetition count');const r=u;for(const i of token.edges)step(i,token.times);assert(u===r,'repetition does not return');
 }
 assert(u===end,'wrong terminal');return {x,n,d,literals};
}
function actualCases(){
 const E=graph(),n=50,s=0,t=49;
 function trace(x,u,w,k){for(const label of w.split(' ')){const i=E.findIndex(e=>e.u===u&&e.w===label);assert(i>=0,'unknown sweep edge');x[i]+=k;u=E[i].v}return u}
 const x=E.map(()=>0n);assert(trace(x,s,'14 10 10 10',1n)===t,'base terminal');
 assert(trace(x,13,'40 12 13 23',1n)===13,'remote loop');
 assert(balanced(E,x,n,s,t)&&!connected(E,x,n,s)&&compress(E,x,n,s,t)===null,'known disconnected relaxation hole');
 assert(x.reduce((a,v,i)=>a+v*BigInt(E[i].n),0n)===8n,'unconnected cost');
 const y=E.map(()=>0n),M=10n**40n;
 trace(y,s,'14 10 10 10',1n);trace(y,1,'20 04 10 10',M+1n);trace(y,2,'40 12 14 s',M+2n);trace(y,2,'30 14 s',M+3n);
 const w=compress(E,y,n,s,t);assert(w!==null,'large supported flow');
 const result=readWord(E,w.word,s,t);assert(same(result.x,y),'compressed multiplicities');
 assert(result.n===9n*M+20n&&same(result.d,[-4n*M-10n,M+3n,-2n*M-5n]),'large exact cost/profile');
 return {largeSelectedRows:result.n.toString(),largeLiteralPieces:result.literals,largeSimpleCircuitTerms:w.simpleCircuits};
}
function exhaustive(){
 const V=3,E=Array.from({length:9},(_,i)=>({u:Math.floor(i/3),v:i%3,n:1,d:[1,-1,0]})),size=3**9;let checked=0,flows=0,trails=0;
 function brute(x){const gone=new Set();function dfs(u,left){
  if(left===0)return u===2;
  const key=u+':'+x.join('');if(gone.has(key))return false;gone.add(key);
  for(let i=3*u;i<3*u+3;i++)if(x[i]){x[i]--;const ok=dfs(E[i].v,left-1);x[i]++;if(ok)return true}return false;
 }return dfs(0,x.reduce((a,b)=>a+b,0));}
 for(let j=0;j<size;j++){
  let k=j;const nums=E.map(()=>{const h=k%3;k=Math.floor(k/3);return h});
  const x=nums.map(BigInt),b=balanced(E,x,V,0,2);if(b)flows++;
  const ok=brute(nums),w=compress(E,x,V,0,2);assert(ok===(w!==null),'brute trail disagreement');
  if(w){assert(same(readWord(E,w.word,0,2).x,x),'brute compressed check');trails++}checked++;
 }
 return {smallMultigraphs:checked,smallBalancedFlows:flows,smallTrails:trails};
}
console.log(JSON.stringify({...actualCases(),...exhaustive()}));
