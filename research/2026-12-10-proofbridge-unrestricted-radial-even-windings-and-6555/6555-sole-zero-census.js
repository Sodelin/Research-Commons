"use strict";
const rg=n=>Array.from({length:n},(_,i)=>i);
function comps(n){return n===0?[[]]:rg(n).flatMap(i=>comps(n-i-1).map(a=>[i+1,...a]));}
const c0=(n,k)=>k===0?(n===0?[[]]:[]):rg(n+1).flatMap(i=>c0(n-i,k-1).map(a=>[i,...a]));
function rank(A){if(!A.length)return 0;const B=A.map(x=>x.map(y=>BigInt(y)));let r=0;
 for(let j=0;j<B[0].length&&r<B.length;j++){
 let k=B.findIndex((x,i)=>i>=r&&x[j]);if(k<0)continue;[B[r],B[k]]=[B[k],B[r]];
 for(let i=r+1;i<B.length;i++)if(B[i][j]!==0n){const a=B[r][j],b=B[i][j]; B[i]=B[i].map((x,t)=>x*a-b*B[r][t]);}
 r++;
 }return r;
}
function positive(A,n){
 let covered=0;
 const rows=A.map(r=>r.map((_,i)=>r.slice(i).reduce((a,b)=>a+BigInt(b),0n)));
 for(let m=1;m<(1<<n);m++){
  if((m&covered)===m)continue;
  const ix=rg(n).filter(i=>m>>i&1),k=ix.length,B=rows.map(r=>ix.map(j=>r[j]));
  let r=0;const piv=[];
  for(let j=0;j<k&&r<B.length;j++){
   const i=B.findIndex((x,v)=>v>=r&&x[j]!==0n);if(i<0)continue;[B[r],B[i]]=[B[i],B[r]];
   if(B[r][j]<0n)B[r]=B[r].map(x=>-x);
   for(let i=r+1;i<B.length;i++)if(B[i][j]){const d=B[r][j],q=B[i][j];B[i]=B[i].map((x,a)=>x*d-q*B[r][a]);}
   piv.push(j);r++;
  }
  if(r!==k-1)continue;
  const f=rg(k).find(i=>!piv.includes(i));const x=Array(k).fill(0n);x[f]=1n;
  for(let i=r-1;i>=0;i--){const a=piv[i],q=B[i].reduce((z,v,j)=>z+(j>a?v*x[j]:0n),0n);for(let j=0;j<k;j++)x[j]*=B[i][a];x[a]=-q;}
  if(x.every(v=>v>0n)){covered|=m;if(covered===(1<<n)-1)return true;}
 }
 return false;
}
const T=(n,a,b,h)=>{const v=Array(n).fill(0);v[a]++;v[b]++;v[h]--;return v;};
const G=v=>[v.flatMap((x,i)=>Array(Math.max(x,0)).fill(i)),v.flatMap((x,i)=>Array(Math.max(-x,0)).fill(i))];
const mul=(a,s)=>a.map(x=>x*s),add=(a,b)=>a.map((x,i)=>x+b[i]),len=a=>a.reduce((z,x)=>z+Math.abs(x),0);
const mask=(N,n)=>{
 const M=[...N,...N],C=rg(2*n).map(()=>rg(2*n).map(()=>0n));let k=0,hi=0n,cap=0n;
 for(let i=0;i<2*n;i++)for(let j=i;j<2*n;j++){
   const b=1n<<BigInt(8*k++),p=i===j?M[i]*(M[i]-1)/2:M[i]*M[j];
   hi|=128n*b;cap|=BigInt(128+p)*b;C[i][j]=C[j][i]=b;
 }
 function demand(A){
  const a=N.slice(),b=N.slice();let r=0n;
  for(const [F,G] of A){
   F.forEach(i=>a[i]--);G.forEach(i=>b[i]--);
   const L=[...F,...G.map(i=>i+n)];
   for(let j=0;j<L.length;j++)for(let i=0;i<j;i++)r+=C[L[i]][L[j]];
  }
  for(let i=0;i<n;i++){if(a[i]<0||a[i]!==b[i])return null;r+=BigInt(a[i])*C[i][i+n];}
  return r;
 }
 return {demand,valid:r=>((cap-r)&hi)===hi};
};

function fingerprint(B){return B.map(g=>g.map(a=>a.slice().sort((x,y)=>x-y).join(",")).join(":")).sort().join(";");}

function basis(A){const B=[];for(const a of A)if(rank([...B,a])>B.length)B.push(a);return B;}
function common(A,B,C,n){
 const a=A.length,b=B.length,c=C.length,R=[];
 for(let j=0;j<n;j++)R.push([...A.map(x=>x[j]),...B.map(x=>-x[j]),...Array(c).fill(0)]);
 for(let j=0;j<n;j++)R.push([...A.map(x=>x[j]),...Array(b).fill(0),...C.map(x=>-x[j])]);
 return rank(R)<a+b+c;
}
const out=[],count=[0,0,0,0,0],summary=[];
for(const N of comps(7)){
 const n=N.length,{demand,valid}=mask(N,n),Tt=[],anchor=N.flatMap((k,i)=>Array.from({length:k},()=>[[i],[i]])),am=demand(anchor);
 for(let h=1;h<n;h++)for(let a=0;a<h;a++)for(let b=a;b<h;b++)if(a!==b||N[a]>=2){
  const t=T(n,a,b,h),B=[G(t),G(mul(t,-1))],m=demand(B);if(m!==null)Tt.push({t,I:[a,b,h],B,m});
 }
 const A=[],seen=new Set();
 function put(V,key,k){const B=V.map(G),m=demand(B),tag=fingerprint(B);if(m!==null&&valid(am+m)&&!seen.has(tag)){seen.add(tag);A.push({B,m,V,key,tag,k,base:basis(V)});}}
 for(const pos of [1,2,3])for(const x of c0(pos,n))for(const y of c0(4-pos,n)){
  const d=add(x,mul(y,-1));if(len(d)===4&&d.find(Boolean)>0)put([d,mul(d,-1)],"","D");
 }
 for(let i=0;i<Tt.length;i++)for(let j=i+1;j<Tt.length;j++){
  const p=Tt[i].t,q=Tt[j].t,key=i+' '+j;
  for(const s of [-1,1])for(const t of [-1,1]){
   const a=mul(p,s),b=mul(q,t),c=mul(add(a,b),-1);if(len(c)===4)put([a,b,c],key,"3");
  }
 }
 const PP=new Map();
 for(let i=0;i<Tt.length;i++)for(let j=i;j<Tt.length;j++){
  const p=Tt[i].t,q=Tt[j].t,key=i+' '+j,tag=add(p,q).join(),alt=PP.get(tag)||[];
  put([p,q,mul(p,-1),mul(q,-1)],i===j?"":key,i===j?"S":"4");
  for(const [a,b] of alt){put([p,q,mul(a,-1),mul(b,-1)],"","G");put([a,b,mul(p,-1),mul(q,-1)],"","G");}
  alt.push([p,q]);PP.set(tag,alt);
 }
 const cache=new Map();let capN=0,posN=0;
 const C=A.map((p,i)=>A.map((q,j)=>i<=j&&valid(am+p.m+q.m)&&rank([...p.base,...q.base])<p.base.length+q.base.length));
 for(let i=0;i<A.length;i++){const p=A[i],P=am+p.m;
   for(let j=i;j<A.length;j++){if(!C[i][j])continue;const q=A[j],Q=P+q.m;
    for(let k=j;k<A.length;k++){
      const r=A[k];if(!C[i][k]||!C[j][k]||!valid(Q+r.m)||!common(p.base,q.base,r.base,n))continue;
      capN++;count[0]++;
      const M=[...p.V,...q.V,...r.V],keys=[...new Set(M.map(v=>(v.find(Boolean)>0?v:mul(v,-1)).join()))].sort();
      const key=keys.join(";");let ok=cache.get(key);if(ok===undefined){ok=rank(M)<n&&positive(M,n);cache.set(key,ok);}
      if(ok){count[1]++;posN++;out.push({N,B:[anchor,p.B,q.B,r.B],kind:[p.k,q.k,r.k]});}
    }
   }
 }
 if(posN)summary.push({N,templates:A.length,capN,posN});
}
if(count[0]!==410 || count[1]!==9)throw Error(JSON.stringify({count,summary}));
console.error(JSON.stringify({count,length:out.length,summary,shapes:Object.fromEntries([...new Set(out.map(x=>x.kind.join("")))].map(s=>[s,out.filter(x=>x.kind.join("")===s).length]))}));
console.log(JSON.stringify(out));
