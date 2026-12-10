"use strict";
const rg=n=>Array.from({length:n},(_,i)=>i);
const add=(a,b)=>a.map((x,i)=>x+b[i]),mul=(a,v)=>a.map(x=>x*v),len=a=>a.reduce((s,x)=>s+Math.abs(x),0);
const sum=a=>a.reduce((x,y)=>x+y,0);
const comp=(n,k)=>k===0?(n===0?[[]]:[]):rg(n+1).flatMap(i=>comp(n-i,k-1).map(a=>[i,...a]));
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
const G=v=>[v.flatMap((x,i)=>Array(Math.max(x,0)).fill(i)),v.flatMap((x,i)=>Array(Math.max(-x,0)).fill(i))];
const T=(n,a,b,h)=>{const v=Array(n).fill(0);v[a]++;v[b]++;v[h]--;return v;};
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const t=a%b;a=b;b=t;}return a;}
function key(D,d,a){
 const v=add(D,mul(d,-D[a])),g=v.reduce(gcd,0);if(!g)return "";
 return mul(v,(v.find(Boolean)>0?1:-1)/g).map(x=>Math.round(x)).join(",");
}
function map(F,G,n){
 const M=[...F,...G],C=rg(2*n).map(()=>rg(2*n).map(()=>0n));let k=0,hi=0n,cap=0n;
 for(let i=0;i<2*n;i++)for(let j=i;j<2*n;j++){
   const b=1n<<BigInt(8*k++),p=i===j?M[i]*(M[i]-1)/2:M[i]*M[j];
   hi|=128n*b;cap|=BigInt(128+p)*b;C[i][j]=C[j][i]=b;
 }
 function demand(A){
  const a=F.slice(),b=G.slice();let r=0n;
  for(const [F,G] of A){
   F.forEach(i=>a[i]--);G.forEach(i=>b[i]--);
   const L=[...F,...G.map(i=>i+n)];
   for(let j=0;j<L.length;j++)for(let i=0;i<j;i++)r+=C[L[i]][L[j]];
  }
  for(let i=0;i<n;i++){if(a[i]<0||a[i]!==b[i])return null;r+=BigInt(a[i])*C[i][i+n];}
  return r;
 }
 return {demand,valid:r=>((cap-r)&hi)===hi};
}
function pick(N,k){
 const P=Array(N.length).fill(0),out=[];
 function f(i,k){if(!k){out.push(P.slice());return;}if(i>=N.length)return;for(let q=0;q<=Math.min(k,N[i]);q++){P[i]=q;f(i+1,k-q);}P[i]=0;}
 f(0,k);return out;
}
function tag(A){return A.map(g=>g.map(x=>x.slice().sort((a,b)=>a-b).join(",")).join(":")).sort().join(";");}

function basis(A){const B=[];for(const a of A)if(rank([...B,a])>B.length)B.push(a);return B;}
function common(A,B,C,n){
 const a=A.length,b=B.length,c=C.length,R=[];
 for(let j=0;j<n;j++)R.push([...A.map(x=>x[j]),...B.map(x=>-x[j]),...Array(c).fill(0)]);
 for(let j=0;j<n;j++)R.push([...A.map(x=>x[j]),...Array(b).fill(0),...C.map(x=>-x[j])]);
 return rank(R)<a+b+c;
}
function possibleRow(v){let u=0,pos=false,neg=false;for(let i=v.length-1;i>=0;i--){u+=v[i];if(u>0)pos=true;if(u<0)neg=true;}return pos===neg;}
let count=[0,0,0,0,0],out=[];

function run(n,d,C0){
 const F0=d.map(x=>Math.max(0,x)),G1=d.map(x=>Math.max(0,-x)),F=C0.map((x,i)=>x+F0[i]),G0=C0.map((x,i)=>x+G1[i]),h=n-1;
 const EQ=F.reduce((s,x,i)=>s+x*G0[i],0);
 count[0]++;
 if(EQ<4||!possibleRow(d))return;
 const hf=F[h],hg=G0[h],rmin=Math.max(hf*(4-Math.floor((7-hg)/2)),hg*(4-Math.floor((7-hf)/2)));
 if(rmin>hf*hg)return;
 if(C0[h]===1&&Math.abs(d[h])>=2)return;
 if(Math.abs(d[h])>=3)return;
 const {demand,valid}=map(F,G0,n),pool=[],dup=new Set();
 function put(V,K){
  const sz=V.reduce((s,v)=>s+v.reduce((t,x)=>t+Math.max(0,x),0),0);
  const eq=7-sz,rH=hf-V.reduce((s,v)=>s+Math.max(0,v[h]),0);
  if(eq>EQ-3||V.some(v=>!possibleRow(v)))return;
  const H=V.map(G),m=demand(H);if(m===null||!valid(m))return;
  const q=tag(H);if(dup.has(q))return;dup.add(q);pool.push({H,m,V,K,eq,rH});
 }
 const all=[];
 for(let h=1;h<n;h++)for(let a=0;a<h;a++)for(let b=a;b<h;b++)all.push(T(n,a,b,h));
 function lit(p,F,G){return p.every((x,i)=>x<=F[i]&&-x<=G[i]);}


 put([d],"X");
 for(let r=0;r<n;r++)if(C0[r]){
  const F1=F0.map((v,i)=>v+Number(i===r)),G2=G1.map((v,i)=>v+Number(i===r));
  for(const k of [1,2,3])for(const a of pick(F1,k))for(const b of pick(G2,4-k)){
   const p=add(a,mul(b,-1)),q=add(d,mul(p,-1));if(len(p)===4&&len(q)===4)put([p,q],"D");
  }
  for(const p of all.flatMap(p=>[-1,1].map(s=>mul(p,s))).filter(p=>lit(p,F1,G2))){
   const q=add(d,mul(p,-1));if(len(q)===5)put([p,q],"S");
  }
 }
 for(let r=0;r<n;r++)if(C0[r])for(let s=r;s<n;s++)if(C0[s]>Number(s===r)){
   const F1=F0.map((a,i)=>a+Number(i===r)+Number(i===s)),G2=G1.map((a,i)=>a+Number(i===r)+Number(i===s));
   const Q=all.flatMap(p=>[-1,1].map(t=>mul(p,t))).filter(p=>lit(p,F1,G2));
   for(let i=0;i<Q.length;i++)for(let j=i;j<Q.length;j++){
    const a=Q[i],b=Q[j],z=add(d,mul(add(a,b),-1));if(len(z)===4)put([a,b,z],"3");
   }
 }
 for(let r=0;r<n;r++)if(C0[r]){
   const F1=F.map((a,i)=>a-Number(i===r)),G2=G0.map((a,i)=>a-Number(i===r));
   const Fp=all.filter(p=>lit(p,F1,G2)),Gp=all.filter(p=>lit(mul(p,-1),F1,G2)),PP=new Map();
   for(let i=0;i<Gp.length;i++)for(let j=i;j<Gp.length;j++){
     const a=Gp[i],b=Gp[j],P=add(a,b);if(!lit(mul(P,-1),F1,G2))continue;
     const key=P.join(),L=PP.get(key)||[];L.push([a,b]);PP.set(key,L);
   }
   for(let i=0;i<Fp.length;i++)for(let j=i;j<Fp.length;j++){
    const a=Fp[i],b=Fp[j],P=add(a,b);if(!lit(P,F1,G2))continue;
    for(const [c,e] of PP.get(add(P,mul(d,-1)).join())||[])put([a,b,mul(c,-1),mul(e,-1)],"4");
   }
 }
 const ok=pool.map((p,i)=>pool.map((q,j)=>i<=j&&p.eq+q.eq+2<=EQ&&valid(p.m+q.m))),L=ok.map(R=>rg(pool.length).filter(i=>R[i]));
 const cache=new Map();
 for(let i=0;i<pool.length;i++)for(const j of L[i]){
   const a=pool[i],b=pool[j],e=a.m+b.m;
   for(const k of L[j]){
    const c=pool[k],m=e+c.m;
    if(!ok[i][k]||a.eq+b.eq+c.eq+1>EQ||!valid(m))continue;
    for(const l of L[k]){
      const q=pool[l];if(!ok[i][l]||!ok[j][l]||a.eq+b.eq+c.eq+q.eq>EQ||a.rH+b.rH+c.rH+q.rH<rmin||!valid(m+q.m))continue;
      count[2]++;
      const M=[d,...a.V,...b.V,...c.V,...q.V],keys=[...new Set(M.map(v=>(v.find(Boolean)>0?v:mul(v,-1)).join()))].sort(),key=keys.join(";");
      let good=cache.get(key);if(good===undefined){good=rank(M)<n&&positive(M,n);cache.set(key,good);}
      if(good){count[3]++;out.push({F,G:G0,E:a.H,profiles:[b.H,c.H,q.H],kind:[a.K,b.K,c.K,q.K]});}
    }
   }
 }
 count[1]+=dup.size;
}


for(let n=3;n<=9;n++){
 for(let j=0;j<n;j++)for(let k=j;k<n;k++)for(let l=k;l<n;l++){
  const C0=rg(n).map(i=>Number(i===n-1)+Number(i===j)+Number(i===k)+Number(i===l));
  const d=Array(n).fill(0);
  function gen(i,p,q,top){
   if(i<0){if(!p&&!q)run(n,d,C0);return;}
   if(i!==n-1){
    for(let x=1;x<=p;x++){d[i]=x;gen(i-1,p-x,q,true);}
    if(top)for(let x=1;x<=q;x++){d[i]=-x;gen(i-1,p,q-x,true);}
   }else{
    for(let x=1;x<=Math.min(C0[i],2,p);x++){d[i]=x;gen(i-1,p-x,q,true);}
   }
   if(C0[i]){d[i]=0;gen(i-1,p,q,top);}
  }
  gen(n-1,3,3,false);
 }
 console.error(JSON.stringify({n,count,out:out.length}));
}
const expected=[31448,2713058,949795,2,0];
if(JSON.stringify(count)!==JSON.stringify(expected)||out.length!==2)throw Error("Changed exact size-three receipt");
console.error(JSON.stringify({count,kind:out.map(o=>o.kind.join(""))}));
console.log(JSON.stringify(out));
