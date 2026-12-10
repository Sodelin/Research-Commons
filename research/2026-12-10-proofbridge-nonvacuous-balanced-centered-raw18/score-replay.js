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

// Fixed-point directed rational intervals; endpoints are integers / S.
const S=1n<<80n;
const F=(a,b)=>a<0n?-((-a+b-1n)/b):a/b, C=(a,b)=>-F(-a,b);
const rI=([a,b])=>[F(a*S,b),C(a*S,b)], I=x=>[BigInt(x)*S,BigInt(x)*S];
const vmin=a=>a.reduce((x,y)=>x<y?x:y),vmax=a=>a.reduce((x,y)=>x>y?x:y);
const plus=([a,b],[c,d])=>[a+c,b+d],minus=([a,b],[c,d])=>[a-d,b-c];
const times=([a,b],[c,d])=>{const x=[a*c,a*d,b*c,b*d];return[F(vmin(x),S),C(vmax(x),S)];};
const over=([a,b],[c,d])=>{if(c<=0n&&d>=0n)throw Error("interval zero");const z=[[a*S,c],[a*S,d],[b*S,c],[b*S,d]].map(([u,v])=>v>0n?[u,v]:[-u,-v]);return[vmin(z.map(([a,b])=>F(a,b))),vmax(z.map(([a,b])=>C(a,b)))];};
const sqi=([a,b])=>{const [c,d]=[a*a,b*b];return[a<=0n&&b>=0n?0n:F(c<d?c:d,S),C(c>d?c:d,S)];};
function sqrtI([a,b]){const root=x=>{if(x<0n)throw Error("sqrt negative");if(!x)return 0n;let z=1n<<BigInt((x.toString(2).length+1)>>1);while(true){const w=(z+x/z)>>1n;if(w>=z)return z;z=w;}};
 const l=root(a*S), h=root(b*S);return[l,h*h===b*S?h:h+1n];}
const absi=([a,b])=>[a<=0n&&b>=0n?0n:vmin([abs(a),abs(b)]),vmax([abs(a),abs(b)])];
const maxzero=a=>a>0n?a:0n;
const A2=rI(rat(441,4)),Q00=rI(rat(192881,16)),A4=sqi(A2);
const shapeDelta=t=>{const u=sqi(t);return sqrtI(plus(times(A4,sqi(minus(I(1),u))),times(I(400),u)));};
const shapeP=t=>over(times(I(2),Q00),plus(times(A2,plus(I(1),sqi(t))),shapeDelta(t)));
const polynomial=(cs,t)=>cs.reduceRight((p,c)=>plus(times(p,t),c),I(0));
const prodP=(A,B)=>conv(A,B);
const powP=(A,n)=>{let P=[rat(1)];while(n--)P=prodP(P,A);return P;};
const powQ=(x,n)=>{let p=rat(1);while(n--)p=mul(p,x);return p;};
function csFor(s,V){
 const R=make(14),s0=powQ(add(rat(1),mul(s,s)),7),u=(V?[-1,3]:[3,1]).map(x=>rat(x,10)),v=(V?[3,1]:[1,-3]).map(x=>rat(x,10));
 return Object.entries(R).map(([j,M])=>{j=+j;const cols=Array.from({length:j+1},(_,i)=>div(sum(M.map((a,k)=>mul(a[i],powQ(s,k)))),s0));const array=Array.from({length:j+1},()=>rat(0));
 for(let i=0;i<=j;i++){const P=prodP(powP(u,j-i),powP(v,i));for(let k=0;k<=j;k++)array[k]=add(array[k],mul(cols[i],P[k]));}
 return array.map(rI);});
}
function valueCs(CS,t,p){
 const Z=CS.map(v=>polynomial(v,t));return polynomial(Z,p);
}
function cap(t,p,Del){
 const alpha=over(times(t,minus(p,A2)),Del);
 const a=[[3,1],[1,-3],[7,-1],[-1,-7]].flatMap(([a,b])=>{const e=plus(I(a),times(I(b),t));if(e[0]<=0n&&e[1]>=0n)return [];return [absi(plus(alpha,over(I(b),e)))];});
 return [vmin(a.map(a=>a[0])),vmin(a.map(a=>a[1]))];
}

function maxEnvelopeRadial(N,M,T,s,dden){
 const CS=[csFor(s,0),csFor(s,1)],delta=rI(rat(1,dden)),maps=[0,1,2,3].map(()=>[]);
 const rad=Array.from({length:M},(_,i)=>{const l=rI(rat(2*i-M,M*dden)),h=rI(rat(2*i+2-M,M*dden)),r=[l[0],h[1]],O=plus(I(1),r);return [r,O,sqi(O),[vmin([O[0],S]),vmax([O[1],S])]];});
 for(let i=0;i<N;i++){
  const l=(BigInt(2*i-N)*S)/BigInt(N),u=(BigInt(2*i+2-N)*S)/BigInt(N),t=[l,u],k2=sqi(t),L=shapeP([l,l]),H=shapeP([u,u]);let p=[vmin([L[0],H[0]]),vmax([L[1],H[1]])];
  if(l<0n&&u>0n)p[1]=shapeP(I(0))[1];
  const q4=times(sqi(p),k2),q2neg=times(A2,times(p,plus(I(1),k2)));
  const CF=CS.map(C=>C.map(r=>polynomial(r,t))), sR=over(sqrtI(p),I(10));
  const opts=[[3,1],[1,-3],[7,-1],[-1,-7]].flatMap(([a,b],k)=>{const z=times(sR,absi(plus(I(a),times(I(b),t))));return z[0]<=0n?[]:[[k,z]];});
  for(const [r,O,O2,O3] of rad){
   const q=minus(times(q2neg,plus(I(2),r)),times(q4,polynomial([I(4),I(6),I(4),I(1)],r)));
   const D=CF.map(C=>maxzero(BigInt(T)*S-times(q,polynomial(C,times(p,O2)))[0]));
   if(D.every(x=>x===0n))continue;
   const Z=opts.map(([k,z])=>{const w=times(z,O3);return [over([w[1]-w[0],w[1]-w[0]],[z[0],z[0]])[1],k,w,z[0]];});
   Z.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);const [_,k,w,m]=Z[0];
   for(let c=0;c<2;c++){if(!D[c])continue;const z=over([0n,D[c]],[m,m])[1];maps[c?[1,0,3,2][k]:k].push([w[0],z,1],[w[1],z,-1]);}
  }
 }
 let sum=0n;
 for(const A of maps){A.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);const count=new Map;let last=0n,max=0n;
  for(const [x,h,d] of A){sum+=(x-last)*max;last=x;const n=(count.get(h)??0)+d;if(n)count.set(h,n);else count.delete(h);if(d>0&&h>max)max=h;else if(d<0&&h===max&&!n)max=[...count.keys()].reduce((a,v)=>a>v?a:v,0n);}
 }
 return {N,M,T,dden,upper:C(sum*2n,S*S).toString()};
}
const z=maxEnvelopeRadial(2048,16,300000,rat(4,5),100);
if(z.upper!=="56812")throw Error("nonvacuous score receipt");
console.log(JSON.stringify({...z,B:5,margin:15940,marginB4:72752}));
