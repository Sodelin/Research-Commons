'use strict';
const assert=require('node:assert/strict'), data=require('./weighted-cap-data.json');
const abs=x=>x<0n?-x:x, gc=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;};
const F=(a,b=1n)=>{if(b<0n){a=-a;b=-b;}const g=gc(a,b);return [a/g,b/g];};
const sub=([a,b],[c,d])=>F(a*d-b*c,b*d), mul=([a,b],[c,d])=>F(a*c,b*d), div=([a,b],[c,d])=>F(a*d,b*c);
const perms=L=>L.length===0?[[]]:L.flatMap((x,i)=>perms(L.filter((_,j)=>j!==i)).map(p=>[x,...p]));
const ids=b=>[0,1,2,3,4].filter(i=>(b>>i)&1);
function parts(left,v=[],out=[]){
 if(!left){out.push(v);return out;}
 const [i,...tail]=ids(left), d=left^(1<<i);
 parts(d,[...v,1<<i],out);
 for(const j of tail)parts(d^(1<<j),[...v,(1<<i)|(1<<j)],out);
 return out;
}
function makev(B){
 let mask=0;for(const [f,g] of B)for(const i of ids(f))for(const j of ids(g))mask|=1<<(5*i+j);
 return {B,mask};
}
const A=[], P=parts(31);
for(const f of P)for(const g of P)if(f.length===g.length)for(const q of perms(g))
 A.push(makev(f.map((x,i)=>[x,q[i]])));
assert.equal(A.length,3870);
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
const mod=1009, mi=[0,1]; for(let i=2;i<mod;i++)mi[i]=mod-(Math.floor(mod/i)*mi[mod%i])%mod;
function rankMod(M){
 const A=M.map(r=>r.map(x=>x<0?x+mod:x));
 let r=0;
 for(let i=0;i<10;i++){
  let p=r;while(p<A.length&&!A[p][i])p++;
  if(p===A.length)continue;
  [A[p],A[r]]=[A[r],A[p]];
  for(let j=r+1;j<A.length;j++)if(A[j][i]){
   const a=A[j][i]*mi[A[r][i]]%mod;
   for(let k=i;k<10;k++)A[j][k]=(A[j][k]+mod-(a*A[r][k])%mod)%mod;
  }
  r++;
 }
 return r;
}
function kernelInt(M){
 const A=M.map(r=>r.map(a=>[BigInt(a),1n])), piv=[];
 let r=0;
 for(let i=0;i<10;i++){
  let p=r;while(p<A.length&&!A[p][i][0])p++;
  if(p===A.length)continue;
  [A[r],A[p]]=[A[p],A[r]]; const d=A[r][i];
  for(let k=i;k<10;k++)A[r][k]=div(A[r][k],d);
  for(let j=0;j<A.length;j++)if(j!==r&&A[j][i][0]){
   const a=A[j][i];
   for(let k=i;k<10;k++)A[j][k]=sub(A[j][k],mul(a,A[r][k]));
  }
  piv.push(i);r++;
 }
 const cols=Array.from({length:10},(_,i)=>i).filter(i=>!piv.includes(i));
 return cols.map(i=>{
  const q=Array.from({length:10},()=>[0n,1n]); q[i]=[1n,1n];
  for(const [j,k] of piv.entries())q[k]=[-A[j][i][0],A[j][i][1]];
  let d=1n; for(const [_,b] of q)d=d*b/gc(d,b);
  return q.map(([a,b])=>a*(d/b));
 });
}
function* subsets(n,k,lo=0,A=[]){
 if(!k){yield A;return;}
 for(let i=lo;i<=n-k;i++)yield* subsets(n,k-1,i+1,[...A,i]);
}
function positive(K){
 const d=K.length;
 if(!d)return false;
 if(d===1)return K[0].every(x=>x>0n)||K[0].every(x=>x<0n);
 for(const I of subsets(10,d)){
  const M=I.map(i=>K.map(col=>col[i])), den=det(M);
  if(!den)continue;
  const s=den>0n?1n:-1n;
  const num=Array.from({length:d},(_,j)=>s*det(M.map(row=>row.map((x,k)=>k===j?1n:x))));
  if(Array.from({length:10},(_,i)=>K.reduce((u,col,j)=>u+col[i]*num[j],0n)).every(x=>x>=abs(den)))return true;
 }
 return false;
}
const groupkey=B=>B.map(([f,g])=>f+':'+g).sort().join(',');
const key=V=>groupkey(V[0])+'|'+V.slice(1).map(groupkey).sort().join('|');
const initial=[makev([[1,3],[6,4],[8,8],[16,16]]),makev([[3,3],[4,12],[24,16]])];
const positiveSeen=new Set(), stats=[];
for(const a of initial){
 const L=A.filter(b=>!(a.mask&b.mask));
 let total=0, modlow=0, npos=0;
 for(let j=0;j<L.length;j++){
  const b=L[j], H=L.slice(j+1).filter(c=>!((a.mask|b.mask)&c.mask));
  for(let k=0;k<H.length;k++)for(let l=k+1;l<H.length;l++){
   const c=H[k],d=H[l];
   if(c.mask&d.mask)continue;
   total++;
   const V=[a.B,b.B,c.B,d.B];
   const M=V.flatMap(B=>B.map(([f,g])=>Array.from({length:10},(_,i)=>i<5?(f>>i)&1:-((g>>(i-5))&1))));
   if(rankMod(M)===10)continue;
   modlow++;
   const K=kernelInt(M);
   assert(K.length<=3);
   if(positive(K)){npos++;const k=key(V);assert(!positiveSeen.has(k));positiveSeen.add(k);}
  }
 }
 stats.push([total,modlow,npos]);
}
assert.deepEqual(stats,[[3858,1352,12],[72,0,0]]);
const polys=[t=>4n*t*(t-1n),t=>-(t-1n)*(t+1n)**2n,t=>-4n*t*(t-1n),t=>(t-1n)*(t+1n)**2n,
 t=>t*(t-2n)**2n,t=>-t*(t-2n)**2n,t=>(2n*t-1n)**2n];
const matrix=(V,t)=>{
 const norms=[[1n,0n],[0n,1n],[1n,1n],[1n,t]],out=[];
 for(let j=0;j<4;j++)for(const [f,g] of V[j]){
  const q=[...ids(f),...ids(g).map(i=>i+5)],a=q[0],[u,v]=norms[j];
  for(const b of q.slice(1)){
   const R=Array(20).fill(0n);R[a]=u;R[a+10]=v;R[b]=-u;R[b+10]=-v;
   out.push([...R.slice(1,10),...R.slice(11)]);
  }
 }
 return out;
};
assert.equal(data.length,12);
for(const {views:V,rows,type} of data){
 assert(positiveSeen.delete(key(V)));
 assert.equal(new Set(rows).size,18);
 // Fourth block-equality rows are linear in t; there are at most seven.
 for(const t of [-4n,-3n,-2n,-1n,0n,1n,2n,3n]){
  const M=matrix(V,t);
  assert.equal(det(rows.map(i=>M[i])),polys[type](t));
 }
}
assert.equal(positiveSeen.size,0);
console.log('Exact positive weight census:',stats,'; 12 harmonic-only geometric minors checked.');
