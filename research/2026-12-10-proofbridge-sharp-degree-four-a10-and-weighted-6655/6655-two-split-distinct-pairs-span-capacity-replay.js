"use strict";
const range=n=>Array.from({length:n},(_,i)=>i);
const comps=(n,k)=>k===0?(n===0?[[]]:[]):range(n+1).flatMap(i=>comps(n-i,k-1).map(a=>[i,...a]));
const perm=(a,b)=>a.map((x,i)=>x-b[i]);
const add=(a,b)=>a.map((x,i)=>x+b[i]);
const neg=a=>a.map(x=>-x);
const s=a=>a.reduce((x,y)=>x+y,0),p=a=>s(a.map(x=>Math.max(0,x))),mult=(a,m)=>a.map(x=>m*x);
const po=(V,n)=>V.flatMap((a,i)=>Array(Math.max(0,a)).fill(i));
const key=(A)=>JSON.stringify(A.map(x=>x.map(Y=>Y.slice().sort((a,b)=>a-b))).sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b))));
function rk(A){const B=A.map(x=>x.slice());let r=0;
 for(let j=0;j<B[0].length&&r<B.length;j++){
 const i=B.findIndex((a,k)=>k>=r&&a[j]);if(i<0)continue;[B[r],B[i]]=[B[i],B[r]];
 for(let i=r+1;i<B.length;i++)if(B[i][j]){const d=B[r][j],q=B[i][j];B[i]=B[i].map((x,k)=>x*d-B[r][k]*q);}r++;
 }return r;
}
function run(params){const [kind,A,C,D]=params,B=C+D-A,K=C+D,X=C-A,Y=D-A;
 const counts=kind===0?[A,C,D,B,K,X]:kind===1?[A,C,D,B,K,Y]:[A,C,D,B,X,Y],T=[...new Set(counts)].sort((a,b)=>a-b),n=T.length, idx=a=>T.indexOf(a);
 const P=(a,b)=>{const v=Array(n).fill(0);v[idx(a)]++;v[idx(b)]++;v[idx(a+b)]--;return v;};
 const [a,b,c,d]=kind===0?[P(A,B),P(C,D),P(A,X),P(X,D)]:kind===1?[P(A,B),P(C,D),P(A,Y),P(Y,C)]:[P(A,X),P(X,D),P(A,Y),P(Y,C)];
 let D0=perm(a,b),D1=perm(c,d);if(D0.join()!=D1.join())throw "bad delta";
 const mk=v=>[po(v),po(neg(v))],M=[a,b,c,d],C0=[M.map((a,i)=>i),M.map((a,i)=>i)]; 
 const five=new Map();function put(R,kind){const B=R.map(mk);if(B.some(([x,y])=>!x.length||!y.length))return;five.set(key(B),{B,kind});}
 for(let i=0;i<2;i++)for(let j=2;j<4;j++)for(const e of [-1,1])for(const f of [-1,1]){
  const r=mult(M[i],e),t=mult(M[j],f),W=perm(perm(D0,r),t);
  if(p(W)+p(neg(W))===4)put([r,t,W],"3");
 }
 for(let i=0;i<4;i++)for(let j=i;j<4;j++)for(let k=0;k<4;k++)for(let l=k;l<4;l++){
   if(i>=2&&j>=2&&k>=2&&l>=2||i<2&&j<2&&k<2&&l<2)continue;
   if(perm(add(M[i],M[j]),add(M[k],M[l])).join()===D0.join())put([M[i],M[j],neg(M[k]),neg(M[l])],"4");
 }
 for(const pos of [1,2,3])for(const u of comps(pos,n))for(const v of comps(4-pos,n)){
  const R=perm(u,v),Q=perm(D0,R);
  if(p(R)+p(neg(R))!==4||p(Q)+p(neg(Q))!==4)continue;
  if(rk([a,c,D0,R])!==3)continue;
  if(rk([D0,R])!==2)continue;
  put([R,Q],s(R)?"T":"B");
 }
 const L=[...five.values()],init=[[mk(a),mk(neg(b))],[mk(c),mk(neg(d))]];
 function cap(F,G,V){
  const H=[...F,...G],R=range(2*n).map(()=>range(2*n).map(()=>0));
  let ok=true;for(const W of V){const A=F.slice(),B=G.slice();
   for(const [P,Q] of W){for(const x of P)A[x]--;for(const y of Q)B[y]--;
    const s=[...P,...Q.map(x=>x+n)].sort((a,b)=>a-b);
    for(let j=0;j<s.length;j++)for(let i=0;i<j;i++)R[s[i]][s[j]]++;
   }
   for(let x=0;x<n;x++){if(A[x]<0||A[x]!==B[x])return false;R[x][x+n]+=A[x];}
  }
  for(let i=0;i<2*n;i++)for(let j=i;j<2*n;j++)if(R[i][j]>(i===j?H[i]*(H[i]-1)/2:H[i]*H[j]))return false;return true;
 }
 const out=[];
 for(const w of comps(5,n)){
  const F=w.map((x,i)=>x+Math.max(0,D0[i])),G=w.map((x,i)=>x+Math.max(0,-D0[i]));
  for(let u=0;u<L.length;u++)for(let v=u;v<L.length;v++){
   if(L[u].kind==="B"&&L[v].kind==="B")continue;
   if(cap(F,G,[...init,L[u].B,L[v].B]))out.push({w,F,G,types:[L[u].kind,L[v].kind],groups:[L[u].B,L[v].B]});
  }
 }
 return {params,T,N:L.length,count:out.length,ex:out};
}
const params=[[0,3,8,10],[0,3,6,10],[0,3,8,8],[0,3,6,6],[1,3,6,8],[1,3,5,6],[1,3,5,8],[2,3,8,10],[2,3,6,10],[2,3,6,9],[2,3,5,6],[2,3,5,8]];
const rows=params.map(run), expect=[0,0,0,2,0,0,0,0,0,0,0,0];
if(rows.some((r,i)=>r.count!==expect[i]))throw Error(JSON.stringify(rows));
const out=rows[3].ex.map(r=>[r.F,r.G,r.types,r.groups]);
const fixed=[[[2,0,2,3],[1,2,1,3],["3","B"],[[[[0,2],[3]],[[2],[0,1]],[[0,3],[1,2]]],[[[0,3],[1,2]],[[2,2],[1,3]]]]],
[[3,0,3,1],[2,2,2,1],["4","4"],[[[[0,2],[3]],[[0,0],[1]],[[3],[0,2]],[[2],[0,1]]],[[[0,2],[3]],[[0,0],[1]],[[3],[0,2]],[[2],[0,1]]]]]];
if(JSON.stringify(out)!==JSON.stringify(fixed))throw Error(JSON.stringify(out));
console.log(JSON.stringify(rows));