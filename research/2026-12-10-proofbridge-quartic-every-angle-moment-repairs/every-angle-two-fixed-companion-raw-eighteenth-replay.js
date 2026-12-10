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

function arrayMixed(a,b,c){
 const n=14,R=make(n),N=[n,n,n],P=Array.from({length:(n+1)**3},()=>rat(0));
 for(let j=0;j<=n;j+=2)for(let y=0;y<=j;y++){
  const fixed=mul(rat(c,25n**7n),sum(R[j].map((A,k)=>mul(rat(a**BigInt(n-k)*b**BigInt(k)),A[y]))));
  for(let s=0;s<=n;s++)P[flatten([s,j-y,y],N)]=add(R[j][s][y],s%2?rat(0):mul(rat(choose(7,s/2)),fixed));
 }
 return P;
}

const A2=rat(441,4),L=rat(13053,5000),U=rat(26107,10000),C=rat(21,5);
function diag(r){
 const z=mul(r,r);
 return sub(mul(sub(A2,mul(rat(16),z)),sub(A2,mul(rat(4),z))),rat(100));
}
if(diag(L)[0]<=0n||diag(U)[0]>=0n||sub(A2,mul(rat(16),mul(U,U)))[0]<=0n||sub(mul(rat(20),A2),mul(rat(224),mul(U,U)))[0]<=0n)throw Error("axial bracket or outward sign");

function certifyArm(W,slo,shi,vertical){
 const n=14,N=[n,n,n];
 const D=vertical?[[slo,shi],[neg(U),U],[L,C]]:[[slo,shi],[L,C],[neg(U),U]];
 let nodes=0,depth=0,positive=0;
 function rec(P,d){
  nodes++;depth=Math.max(depth,d);
  if(P.every(x=>x>0n)){positive++;return true;}
  if(d===29||nodes>=15000)return false;
  const j=[1,2,1,2,0][d%5];
  return splitND(P,N,j).every(F=>rec(F,d+1));
 }
 const ok=rec(bernND(W,N,D.map(x=>x[0]),D.map(x=>x[1])),0);
 return [ok,nodes,depth,positive];
}
const got=[];
for(const [a,b,lo,hi] of [[-3n,4n,0,1],[4n,3n,-1,0]]){
 const W=arrayMixed(a,b,6n); W[0]=sub(W[0],rat(1));
 for(const V of [false,true])got.push(certifyArm(W,rat(lo),rat(hi),V));
}
if(JSON.stringify(got)!=="[[true,5,2,3],[true,5,2,3],[true,5,2,3],[true,7,3,4]]")throw Error("exact four-arm receipt");
console.log(JSON.stringify(got));
