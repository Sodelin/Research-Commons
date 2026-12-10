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

function pwr(x,n){let a=rat(1);for(let i=0;i<n;i++)a=mul(a,x);return a;}
function endpoints(p,q,K=42){
 const A=rat(441,4);let lo=rat(0),hi=div(A,rat(Math.max(p*p,q*q)));
 const f=w=>sub(mul(sub(A,mul(rat(p*p),w)),sub(A,mul(rat(q*q),w))),rat(100));
 if(f(lo)[0]<=0n||f(hi)[0]>=0n)throw Error("Initial radial bracket");
 for(let i=0;i<K;i++){const mid=mul(add(lo,hi),rat(1,2));if(f(mid)[0]>0n)lo=mid;else hi=mid;}
 if(f(lo)[0]<=0n||f(hi)[0]>0n)throw Error("Final radial bracket");return [lo,hi];
}
const pos=a=>a[0]>0n, negv=a=>a[0]<0n;
function bernsteinRow(C){const n=C.length-1;return C.map((_,i)=>sum(C.map((c,p)=>mul(c,sum(Array.from({length:Math.min(i,p)+1},(_,k)=>rat(choose(i,k)*choose(p,k)*(1n<<BigInt(k))*(p%2===k%2?1n:-1n),choose(n,k))))))));}
function boundaryRanges(n,p,q,R){
 const a=rat(3*p+q,10),b=rat(p-3*q,10),[l,h]=endpoints(p,q),ones=[],errs=[];
 for(let j=0;j<=n;j+=2){
  const B=bernsteinRow(R[j].map(row=>sum(row.map((c,i)=>mul(c,mul(pwr(a,j-i),pwr(b,i)))))));
  ones.push(B.map(c=>mul(c,pwr(l,j/2))));
  errs.push(B.map(c=>mul(c,sub(pwr(h,j/2),pwr(l,j/2)))));
 }
 const low=ones[0].map((_,i)=>sum(ones.map((B,j)=>add(B[i],negv(errs[j][i])?errs[j][i]:rat(0)))));
 const high=ones[0].map((_,i)=>sum(ones.map((B,j)=>add(B[i],pos(errs[j][i])?errs[j][i]:rat(0)))));
 const den=low.concat(high).reduce((d,x)=>lcm(d,x[1]),1n);
 return [low.map(([a,b])=>a*(den/b)),high.map(([a,b])=>a*(den/b)),[p,q]];
}
function bisect(row){let r=row.slice();const L=[],H=[],n=r.length-1;for(let i=0;i<=n;i++){L.push(r[0]<<BigInt(n-i));H.unshift(r.at(-1)<<BigInt(n-i));r=r.slice(1).map((x,j)=>x+r[j]);}return [L,H];}
function certify(n,lo=-1,hi=1){
 const R=make(n),P=[];for(let p=-9;p<=9;p++)for(let q=0;q<=9;q++)if(Math.max(Math.abs(p),q)===9)P.push(boundaryRanges(n,p,q,R));
 let nodes=0,deepest=0,fail=null,leaves=[];
 function rec(P,d,x,y){
   nodes++;deepest=Math.max(deepest,d);
   const plus=P.find(([l])=>l.every(x=>x>0n)),minus=P.find(([,h])=>h.every(x=>x<0n));
   if(plus&&minus){leaves.push([x,y,plus[2],minus[2]]);return true;}
   if(d===16){fail=[x,y];return false;}
   const B=P.map(([l,h,p])=>{const L=bisect(l),H=bisect(h);return [[L[0],H[0],p],[L[1],H[1],p]];});const m=(x+y)/2;
   return rec(B.map(b=>b[0]),d+1,x,m)&&rec(B.map(b=>b[1]),d+1,m,y);
 }
 return {ok:rec(P,0,lo,hi),nodes,deepest,fail,leaves};
}

function phase(C,lo,hi){
 const n=C.length-1,d=sub(hi,lo);
 const c=[];
 for(let i=0;i<=n;i++){
   let z=rat(0);
   for(let p=0;p<=n;p++)for(let k=0;k<=Math.min(i,p);k++)
    z=add(z,mul(C[p],mul(rat(choose(i,k)*choose(p,k),choose(n,k)),mul(pwr(lo,p-k),pwr(d,k)))));
   c.push(z);
 }
 const e=c.reduce((d,r)=>lcm(d,r[1]),1n);
 return c.map(([a,b])=>a*(e/b));
}
function interiorCoeffs(R,n,x,y){
 const a=3*x+y,b=x-3*y;
 if (Math.abs(2*a)>=21||Math.abs(2*b)>=21||(441-4*a*a)*(441-4*b*b)<=1600)throw Error("witness not strictly inside true oval");
 return Array.from({length:n+1},(_,k)=>sum(Object.entries(R).flatMap(([j,M])=>M[k].map((c,i)=>mul(c,rat(BigInt(x)**BigInt(+j-i)*BigInt(y)**BigInt(i)))))));
}
function interior16(){
 const n=12,R=make(n),P=[];
 for(let x=-4;x<=4;x++)for(let y=-4;y<=4;y++){
  const a=3*x+y,b=x-3*y;
  if (Math.abs(2*a)<21&&Math.abs(2*b)<21&&(441-4*a*a)*(441-4*b*b)>1600)
   P.push([phase(interiorCoeffs(R,n,x,y),rat(-1),rat(1)),[x,y]]);
 }
 function rec(P,lo,hi,d){
  const plus=P.find(([c])=>c.every(x=>x>0n)),minus=P.find(([c])=>c.every(x=>x<0n));
  if(plus&&minus)return [[lo,hi,plus[1],minus[1]]];
  if(d===8)throw Error("interior 16 not certified");
  const B=P.map(([c,p])=>[bisect(c),p]), mid=(lo+hi)/2;
  return rec(B.map(([b,p])=>[b[0],p]),lo,mid,d+1).concat(rec(B.map(([b,p])=>[b[1],p]),mid,hi,d+1));
 }
 return rec(P,-1,1,0);
}
function interior12(){
 const n=8,R=make(n),a=rat(-3,5),b=rat(-2,5);
 return [[0,0],[1,1]].map(([x,y])=>
 phase(interiorCoeffs(R,n,x,y),a,b).map(z=>z>0n?1:z<0n?-1:0));
}
const got=[["interior12",interior12()],["interior16",interior16()],["boundary18",certify(14)],["boundary20",certify(16)]];
if (JSON.stringify(got)!== "[[\"interior12\",[[-1,-1,-1,-1,-1,-1,-1,-1,-1],[1,1,1,1,1,1,1,1,1]]],[\"interior16\",[[-1,0,[-4,2],[-2,-2]],[0,1,[-4,2],[-2,0]]]],[\"boundary18\",{\"ok\":true,\"nodes\":7,\"deepest\":3,\"fail\":null,\"leaves\":[[-1,0,[-9,8],[-9,2]],[0,0.25,[-9,5],[-9,0]],[0.25,0.5,[-9,3],[9,1]],[0.5,1,[-9,0],[7,9]]]}],[\"boundary20\",{\"ok\":true,\"nodes\":3,\"deepest\":1,\"fail\":null,\"leaves\":[[-1,0,[-2,9],[-9,4]],[0,1,[-9,0],[3,9]]]}]]") throw Error("Finite spline obstruction counts differ");
console.log(JSON.stringify(got));
