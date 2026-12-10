"use strict";
const abs=a=>a<0n?-a:a,gcd=(a,b)=>b?gcd(b,a%b):abs(a),lcm=(a,b)=>a/gcd(a,b)*b;
function rat(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("division zero");if(!a)return[0n,1n];if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];}
const add=([a,b],[c,d])=>rat(a*d+c*b,b*d),neg=([a,b])=>[-a,b],sub=(a,b)=>add(a,neg(b)),mul=([a,b],[c,d])=>rat(a*c,b*d),div=([a,b],[c,d])=>rat(a*d,b*c),sum=A=>A.reduce(add,rat(0));
const choose=(n,k)=>{if(k<0||k>n)return 0n;let z=1n;for(let i=1;i<=k;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;};
function fall(n,k){let z=1n;for(let i=0;i<k;i++)z*=BigInt(n-i);return z;}
const Q4=[9,-48,46,48,9].map(x=>rat(x)),Q2=[rat(-2205,2),rat(0),rat(-2205,2)],Q0=[rat(192881,16)];
const conv=(A,B)=>Array.from({length:A.length+B.length-1},(_,j)=>sum(A.map((a,i)=>mul(a,B[j-i]||rat(0)))));
function D(P){let n=P.length-1;return Array.from({length:n-3},(_,j)=>sum([[-2n,3,1],[3n,2,2],[2n,1,3]].map(([c,a,b])=>mul(rat(c*fall(n-j-b,a)*fall(j+b,b)),P[j+b]||rat(0)))));}
function invert(A){const n=A.length,M=A.map((r,i)=>[...r,...Array.from({length:n},(_,j)=>rat(i===j?1:0))]);for(let j=0;j<n;j++){const i=M.findIndex((r,i)=>i>=j&&r[j][0]);if(i<0)throw Error("singular");[M[i],M[j]]=[M[j],M[i]];const p=M[j][j];M[j]=M[j].map(x=>div(x,p));for(let i=0;i<n;i++)if(i!==j&&M[i][j][0]){const m=M[i][j];M[i]=M[i].map((x,k)=>sub(x,mul(m,M[j][k])));}}return M.map(r=>r.slice(n));}
function mat(A,b){return A.map(r=>sum(r.map((x,j)=>mul(x,b[j]))));}
function make(n){const T={};for(let j=0;j<=n;j+=2){const C=Array.from({length:j+1},(_,i)=>D(conv(Q4,Array.from({length:j+1},(_,k)=>rat(+(k===i))))));T[j]=invert(C[0].map((_,i)=>C.map(a=>a[i])));}
const Rs={};for(let k=0;k<=n;k++){const R={};R[n]=mat(T[n],Array.from({length:n+1},(_,j)=>rat(j===k?choose(n,k):0)));for(let j=n-2;j>=0;j-=2){const A=D(conv(R[j+2],Q2)),B=R[j+4]?D(conv(R[j+4],Q0)):A.map(()=>rat(0));R[j]=mat(T[j],A.map((a,i)=>neg(add(a,B[i]))));}for(let j=0;j<=n;j+=2)(Rs[j]??=[]).push(R[j]);}return Rs;}
function bern(P,loS=-1,hiS=1,loT=-1,hiT=1){const n=P.length-1,m=P[0].length-1;const C=Array.from({length:n+1},()=>Array.from({length:m+1},()=>rat(0)));
for(let i=0;i<=n;i++)for(let j=0;j<=m;j++)for(let k=0;k<=i;k++)for(let l=0;l<=j;l++){const scale=choose(i,k)*choose(j,l)*BigInt(loS)**BigInt(i-k)*BigInt(loT)**BigInt(j-l)*BigInt(hiS-loS)**BigInt(k)*BigInt(hiT-loT)**BigInt(l);C[k][l]=add(C[k][l],mul(P[i][j],rat(scale)));}
const B=C.map((_,i)=>C[0].map((_,j)=>sum(C.slice(0,i+1).flatMap((r,k)=>r.slice(0,j+1).map((c,l)=>mul(c,rat(choose(i,k)*choose(j,l),choose(n,k)*choose(m,l))))))));const k=B.flat().reduce((a,r)=>lcm(a,r[1]),1n);return B.map(r=>r.map(([a,b])=>a*(k/b)));}
function split(A,which){const M=which?A[0].map((_,j)=>A.map(r=>r[j])):A;const L=[],R=[];for(const row of M){let P=row.slice(),n=row.length-1;const l=[],r=[];for(let j=0;j<=n;j++){l.push(P[0]<<(BigInt(n-j)));r.unshift(P.at(-1)<<(BigInt(n-j)));P=P.slice(1).map((v,i)=>v+P[i]);}L.push(l);R.push(r);}return which?[L[0].map((_,j)=>L.map(r=>r[j])),R[0].map((_,j)=>R.map(r=>r[j]))]:[L,R];}
function cert(A,maxDepth=20){let nodes=0,depth=0;const go=(A,d)=>{nodes++;depth=Math.max(depth,d);if(A.flat().every(x=>x>0n))return true;if(d===maxDepth)return false;return split(A,d%2).every(B=>go(B,d+1));};return {ok:go(A,0),nodes,depth};}
function run(n){const R=make(n),out={};for(let j=0;j<=n;j+=2)out[j]=[R[j],R[j].map(r=>r.slice().reverse())].map(P=>cert(bern(P)));return out;}

function indices(N){let a=[[]];for(const n of N)a=a.flatMap(p=>Array.from({length:n+1},(_,i)=>[...p,i]));return a;}
function flatten(I,N){return I.reduce((a,x,j)=>a*(N[j]+1)+x,0);}
function transformAxis(P,N,j,M){const I=indices(N);return I.map(v=>sum(M[v[j]].map((a,k)=>{const w=v.slice();w[j]=k;return mul(a,P[flatten(w,N)]);}))); }
function bernND(P,N,lo,hi){
 for(let j=0;j<N.length;j++){
   const n=N[j],L=lo[j],H=hi[j],D=sub(H,L),power=(t,k)=>{let a=rat(1);while(k--)a=mul(a,t);return a;};
   const M=Array.from({length:n+1},(_,i)=>Array.from({length:n+1},(_,p)=>{
     const ary=Array.from({length:Math.min(i,p)+1},(_,k)=>mul(rat(choose(i,k)*choose(p,k),choose(n,k)),mul(power(L,p-k),power(D,k))));
     return sum(ary);
   }));
   P=transformAxis(P,N,j,M);
 }
 const d=P.reduce((a,r)=>lcm(a,r[1]),1n);return P.map(([a,b])=>a*(d/b));
}
function splitND(P,N,j){
 const A=P.slice(),B=P.slice(),n=N[j];
 for(const v of indices(N).filter(v=>v[j]===0)){
  let C=Array.from({length:n+1},(_,i)=>{const w=v.slice();w[j]=i;return P[flatten(w,N)];});
  for(let k=0;k<=n;k++){const a=v.slice(),b=v.slice();a[j]=k;b[j]=n-k;A[flatten(a,N)]=C[0]<<BigInt(n-k);B[flatten(b,N)]=C.at(-1)<<BigInt(n-k);C=C.slice(1).map((x,i)=>x+C[i]);}
 }
 return[A,B];
}
function certND(P,N,maxDepth=36){
 let nodes=0,depth=0,seenNegative=false;
 const corners=indices(N).filter(v=>v.every((x,j)=>!x||x===N[j])).map(v=>flatten(v,N));
 function rec(P,d){nodes++;depth=Math.max(depth,d);if(P.every(x=>x>0n))return true;if(corners.some(i=>P[i]<0n)){seenNegative=true;return false;}if(d===maxDepth)return false;return splitND(P,N,d%N.length).every(C=>rec(C,d+1));}
 const ok=rec(P,0);return{ok,nodes,depth,seenNegative};
}
function full(n,side=rat(21,5),maxDepth=36){
 const R=make(n),N=[n,n,n],P=Array.from({length:(n+1)**3},()=>rat(0));
 for(let j=0;j<=n;j+=2)for(let s=0;s<=n;s++)for(let y=0;y<=j;y++)P[flatten([s,j-y,y],N)]=R[j][s][y];
 return certND(bernND(P,N,[rat(-1),neg(side),neg(side)],[rat(1),side,side]),N,maxDepth);
}

function subrange(n,lo,hi){const R=make(n),N=[n,n,n],P=Array.from({length:(n+1)**3},()=>rat(0));for(let j=0;j<=n;j+=2)for(let s=0;s<=n;s++)for(let y=0;y<=j;y++)P[flatten([s,j-y,y],N)]=R[j][s][y];const t=rat(21,5);return certND(bernND(P,N,[lo,neg(t),neg(t)],[hi,t,t]),N,28);}


function allSigns(n){
 const R=make(n),N=[n],P=Array.from({length:9},(_,i)=>i-4),wrap=[];
 for(const x of P)for(const y of P){
  // Keep only points strictly inside the quartic target, not just its axial box.
  const A=3*x+y,B=x-3*y;
  if(4*A*A>=441 || 4*B*B>=441 || (441-4*A*A)*(441-4*B*B)<=1600) continue;
  const coeff=Array.from({length:n+1},(_,k)=>sum(Object.entries(R).flatMap(([j,M])=>M[k].map((c,i)=>mul(c,rat(BigInt(x)**BigInt(+j-i)*BigInt(y)**BigInt(i)))))));
  wrap.push(bernND(coeff,N,[rat(-1)],[rat(1)]));
 }
 let nodes=0,depth=0,fail=null;
 function search(P,d,a,b){
  nodes++;depth=Math.max(depth,d);
  if(P.some(v=>v.every(x=>x>0n))&&P.some(v=>v.every(x=>x<0n)))return true;
  if(d===24){fail=[a,b];return false;}
  const u=P.map(v=>splitND(v,N,0)),c=(a+b)/2;
  return search(u.map(z=>z[0]),d+1,a,c)&&search(u.map(z=>z[1]),d+1,c,b);
 }
 return{ok:search(wrap,0,-1,1),nodes,depth,fail};
}
const res=[12,14].map(n=>[n+4,allSigns(n)]);
if(JSON.stringify(res)!=='[[16,{"ok":true,"nodes":3,"depth":1,"fail":null}],[18,{"ok":true,"nodes":15,"depth":5,"fail":null}]]')throw Error("All-angle polynomial obstruction changed");
console.log(JSON.stringify(res));
