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
let count=[0,0,0,0,0,0],out=[];
function run(n,p,q,C0){
 const d=add(p,mul(q,-1)),A=d.findIndex(x=>x===1);
 const F=C0.map((x,i)=>x+Math.max(d[i],0)),G0=C0.map((x,i)=>x+Math.max(-d[i],0));


 count[0]++;
 const EQ=F.reduce((u,v,i)=>u+v*G0[i]-C0[i],0);
 if(EQ<3){count[5]++;return;}
 const {demand,valid}=map(F,G0,n),pool=[],dup=new Set();
 const E=[G(p),G(mul(q,-1))],em=demand(E),pQ=add(p,mul(d,-p[A]));
 if(em===null||!valid(em))throw Error("invalid anchor");
 count[4]++;
 const locked=rg(n).filter(i=>C0[i]===1&&d[i]===0);
 function possibleRow(v){
   let u=0,pos=false,neg=false;
   for(let i=v.length-1;i>=0;i--){u+=v[i];if(u>0)pos=true;if(u<0)neg=true;}
   return pos===neg;
 }
 function put(V,K){
  if(locked.some(i=>!V.some(v=>v[i]>0)||!V.some(v=>v[i]<0)))return;
  const eq=7-V.reduce((s,v)=>s+v.reduce((t,x)=>t+Math.max(0,x),0),0);
  if(eq>EQ-2||V.some(v=>!possibleRow(v)))return;
  const H=V.map(G),m=demand(H);if(m===null||!valid(em+m))return;
  const q=tag(H);if(dup.has(q))return;
  const P=basis(V.map(v=>add(v,mul(d,-v[A]))));if(!P.length&&K!=="X")return;
  dup.add(q);pool.push({H,m,V,P,K,eq});
 }
 put([d],"X");
 for(const pos of [1,2,3])for(const x of pick(F,pos))for(const y of pick(G0,4-pos)){
  const q=add(x,mul(y,-1)),r=add(d,mul(q,-1));if(len(q)!==4||len(r)!==4)continue;put([q,r],"D");
 }
 const Tt=[]; 
 for(let h=1;h<n;h++)for(let a=0;a<h;a++)for(let b=a;b<h;b++){
  const p=T(n,a,b,h);
  const good=[-1,1].filter(s=>demandTriple(mul(p,s),F,G0));
  if(!good.length)continue;
  Tt.push({p,good});
  for(const s of good){
   const q=mul(p,s),r=add(d,mul(q,-1));if(len(r)!==5)continue;put([q,r],"S");
  }
 }
 function demandTriple(p,F,G){return p.every((x,i)=>x<=F[i]&&-x<=G[i]);}
 const PP=new Map(),QQ=[];
 for(let i=0;i<Tt.length;i++)for(let j=i;j<Tt.length;j++){
   const a=Tt[i],b=Tt[j];
   for(const s of a.good)for(const t of b.good){
    const x=mul(a.p,s),y=mul(b.p,t),z=add(d,mul(add(x,y),-1));if(len(z)===4)put([x,y,z],"3");
   }
   const P=add(a.p,b.p),K=P.join();
   if(a.good.includes(1)&&b.good.includes(1))QQ.push({a:a.p,b:b.p,P});
   if(a.good.includes(-1)&&b.good.includes(-1)){const L=PP.get(K)||[];L.push([a.p,b.p]);PP.set(K,L);}
 }
 for(const {a,b,P} of QQ){
  for(const [c,e] of PP.get(add(P,mul(d,-1)).join())||[])put([a,b,mul(c,-1),mul(e,-1)],"4");
 }

 const cache=new Map();
 {
  const j0=pQ.findIndex(Boolean);
  const Q2=v=>add(mul(v,pQ[j0]),mul(pQ,-v[j0]));
  const P=pool.filter(t=>valid(em+t.m)).map(t=>({...t,fit:rank([...t.P,pQ])===t.P.length,Z:basis(t.P.map(Q2))}));
  const C=P.map((a,i)=>P.map((b,j)=>i<=j&&a.eq+b.eq<=EQ-1&&valid(em+a.m+b.m)&&(a.fit||b.fit||rank([...a.Z,...b.Z])<a.Z.length+b.Z.length)));
  for(let i=0;i<P.length;i++)for(let j=i;j<P.length;j++){
   if(!C[i][j])continue;
   const a=P[i],b=P[j],e=em+a.m+b.m;
   for(let k=j;k<P.length;k++){
    const c=P[k];if(!C[i][k]||!C[j][k]||a.eq+b.eq+c.eq>EQ||!valid(e+c.m))continue;
    if([a,b,c].filter(o=>o.Z.length===0).length>=2)continue;
    if([a,b,c].filter(o=>o.V.every(v=>v.reduce((u,w)=>u+w,0)===0)).length>=2)continue;
    if(Number(a.fit)+Number(b.fit)+Number(c.fit)<2&&!common(a.Z,b.Z,c.Z,n))continue;
    count[2]++;
    const M=[p,q,...a.V,...b.V,...c.V],keys=[...new Set(M.map(v=>(v.find(Boolean)>0?v:mul(v,-1)).join()))].sort(),key=keys.join(";");
    let ok=cache.get(key);if(ok===undefined){ok=rank(M)<n&&positive(M,n);cache.set(key,ok);}
    if(ok){count[3]++;out.push({F,G:G0,E,profiles:[a,b,c].map(x=>x.H),kind:[a,b,c].map(x=>x.K)});}
   }
  }
 }
 count[1]+=dup.size;
}

for(let n=3;n<=10;n++){
 for(let H=1;H<n;H++)for(let h=1;h<H;h++)for(let a=0;a<h;a++)for(let b=a;b<h;b++)for(let x=0;x<H;x++)for(let y=x;y<H;y++){
  if([a,b].some(w=>w===x||w===y)||a>=x&&b>=y)continue;
  const k=new Set([a,b,h,x,y,H]).size,seed=rg(n).map(i=>[a,b,h,x,y,H].includes(i)?0:1);
  if(n-k>4)continue;
  const p=T(n,a,b,h),q=T(n,x,y,H);
  if(!positive([p,q],n))continue;
  for(const c of comp(4-(n-k),n))run(n,p,q,add(c,seed));
 }
 console.error(JSON.stringify({n,count,out:out.length}));
}
if(count.join()!=="45760,610177,10905,2,24162,21598")throw Error(JSON.stringify(count));
console.error(JSON.stringify({count,sp:Object.fromEntries([...new Set(out.map(o=>o.kind.join("")))].map(k=>[k,out.filter(o=>o.kind.join("")===k).length]))}));
console.log(JSON.stringify(out));
