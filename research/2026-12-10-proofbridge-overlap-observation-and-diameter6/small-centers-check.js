'use strict';
const assert=require('node:assert/strict');
const cert=require('./small-centers-data.json');
const perm=L=>L.length===0?[[]]:L.flatMap((x,i)=>perm(L.filter((_,j)=>i!==j)).map(p=>[x,...p]));
const apart=(a,b)=>a.every((x,i)=>b[i]!==x);
function matchings(n){
 const id=Array.from({length:n},(_,i)=>i);
 const ps=perm(id).filter(p=>n!==5||apart(p,id));
 const out=[];
 const walk=W=>{
  if(W.length===4){out.push(W);return;}
  for(const p of ps)if(W.every(q=>apart(p,q)))walk([...W,p]);
 };
 walk(n===4?[id]:[]); return out;
}
function matrix(P,t){
 const n=P[0].length, q0=P[0],q1=P[1], M=[];
 for(let j=2;j<=3;j++)for(let i=1;i<n;i++){
  const d=j===2?1n:t, R=Array(2*n).fill(0n);
  R[i]++;R[q0.indexOf(P[j][i])]--;R[n+i]+=d;R[n+q1.indexOf(P[j][i])]-=d;
  M.push([...R.slice(1,n),...R.slice(n+1)]);
 }
 return M;
}
function det(M){
 M=M.map(r=>r.slice());let prev=1n,sign=1n;
 for(let k=0;k<M.length-1;k++){
  let p=k;while(p<M.length&&M[p][k]===0n)p++;
  if(p===M.length)return 0n;
  if(p!==k){[M[k],M[p]]=[M[p],M[k]];sign=-sign;}
  let q=M[k][k];
  for(let i=k+1;i<M.length;i++)for(let j=k+1;j<M.length;j++){
   let a=q*M[i][j]-M[i][k]*M[k][j];
   assert.equal(a%prev,0n);M[i][j]=a/prev;
  }
  for(let i=k+1;i<M.length;i++)M[i][k]=0n;
  prev=q;
 }
 return sign*M.at(-1).at(-1);
}
const ts=[-2n,-1n,0n,2n,3n];
const poly4=[t=>-4n*t*(t-1n),t=>(t-1n)*(t+1n)**2n,t=>t*(t-2n)**2n,t=>-((2n*t-1n)**2n)];
const counts4=[0,0,0,0];
for(const P of matchings(4)){
 const vals=ts.slice(0,4).map(t=>det(matrix(P,t)));
 const k=poly4.findIndex(h=>ts.slice(0,4).every((t,i)=>h(t)===vals[i]));
 assert(k>=0);counts4[k]++;
}
assert.deepEqual(counts4,[6,6,6,6]);
const M5=matchings(5), key=P=>P.flat().join(''), set=new Map(M5.map(P=>[key(P),P]));
assert.equal(set.size,1344);
const group=perm([0,1,2,3,4]), reps=[];
for (const k of [...set.keys()].sort()){
 if(!set.has(k))continue;
 const P=set.get(k), orbit=new Set(group.map(p=>key(P.map(r=>p.map((_,i)=>p[r[p.indexOf(i)]])))));
 for(const q of orbit){assert(set.has(q));set.delete(q);}
 reps.push([P,orbit.size]);
}
assert.equal(reps.length,16);
const nonzero={2:t=>(t*t-t+1n)**2n,3:t=>(t*t-t+1n)**2n,
 8:t=>(t*t+t-1n)**2n,9:t=>(t*t-t-1n)**2n,12:t=>(t*t+t-1n)**2n,
 13:t=>(t*t-t-1n)**2n,14:t=>(t*t-3n*t+1n)**2n,15:t=>(t*t-3n*t+1n)**2n};
const minors={0:t=>1n-t,1:t=>-(t-1n)*(2n*t-1n),4:t=>-t*(t-2n),
 5:t=>t,6:t=>-1n,7:t=>-t,10:t=>2n*t,11:t=>-t};
function shift([a,b,c]){a=BigInt(a);b=BigInt(b);c=BigInt(c);return [a+2n*b+4n*c,b+4n*c,c];}
const sub=(a,b)=>a.map((x,i)=>x-b[i]);
function mul(a,b){
 const c=Array(a.length+b.length-1).fill(0n);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
 return c;
}
function cross(a,b,c){return sub(mul(sub(b[0],a[0]),sub(c[1],a[1])),mul(sub(b[1],a[1]),sub(c[0],a[0])));}
const evaluate=([a,b,c],t)=>BigInt(a)+BigInt(b)*t+BigInt(c)*t*t;
let good=0,bad=0;
for(const [k,[P,w]] of reps.entries()){
 if(nonzero[k]){
  assert.equal(w,[2,3].includes(k)?120:24);bad+=w;
  for(const t of ts)assert.equal(det(matrix(P,t)),nonzero[k](t));
  continue;
 }
 assert.equal(w,120);good+=w;
 const {p,v,triangle}=cert[k];
 assert.deepEqual(P,p);
 for(const t of ts)assert.equal(det(matrix(P,t)),0n);
 for(const t of ts.slice(0,4)){
  const M=matrix(P,t), z=v.map(q=>evaluate(q,t));
  assert.equal(det(M.slice(0,7).map(r=>r.slice(0,7))),minors[k](t));
  assert(M.every(r=>r.reduce((s,x,i)=>s+x*z[i],0n)===0n));
 }
 const ps=v.map(shift);
 assert(ps[7][0]>0n&&ps[7].every(c=>c>=0n));
 const zero=[0n,0n,0n], X=[zero,...ps.slice(0,4)],Y=[zero,...ps.slice(4)];
 const F=X.map((x,i)=>[x,Y[i]]);
 const G=X.map((_,i)=>[X[P[0].indexOf(i)],Y[P[1].indexOf(i)]]);
 const [tri,g,s0]=triangle,[a,b,c]=tri.map(i=>F[i]),z=G[g],s=BigInt(s0);
 const coeff=[cross(a,b,c),cross(a,b,z),cross(b,c,z),cross(c,a,z)];
 assert(s*coeff[0][0]>0n);
 assert(coeff.every(p=>p.every(x=>s*x>=0n)));
}
assert.equal(good,960);assert.equal(bad,384);
console.log('Exact: 24 normalized four-center systems; 1344 normalized five-center systems in 16 orbits; 8 rank/minor/kernel/hull certificates.');
