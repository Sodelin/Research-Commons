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

const COL=[[-483,102,-1,1],[-483,279,1,1],[-468,57,-1,1],[-468,72,1,1],[-453,27,1,1],[-453,294,-1,1],[-438,-27,-1,1],[-438,294,1,1],[-423,-72,-1,1],[-423,-57,1,1],[-408,-102,1,1],[-408,309,-1,1],[-354,-279,-1,1],[-354,324,1,1],[-339,-324,-1,1],[-339,-309,1,1]];
const SUB=COL.flatMap(([x,y,s,w])=>[[x,y,s,w],[-y,x,s,w],[-x,-y,s,w],[y,-x,s,w]]);
const eps=1n<<13n, E=rI(rat(1,eps))[1], del=rI(rat(1,100)), LL=[[1,0],[0,1],[2,1],[-1,2]],FS=LL.map(()=>new Map),SW=LL.map(()=>[]);
if(new Set(SUB.map(([x,y])=>x+","+y)).size!==64)throw Error("distinct site guard");
let Vlower=0n,maxr=0n;const q0=rI(rat(192881,16));
for(const [x,y,s,w] of SUB){
 const IX=rI(rat(x,128)),IY=rI(rat(y,128)),X=[IX[0]-E,IX[1]+E],Y=[IY[0]-E,IY[1]+E];
 const a=plus(times(I(3),X),Y),b=minus(X,times(I(3),Y)),aa=sqi(a),bb=sqi(b);
 const u=minus(A2,aa),v=minus(A2,bb),q=minus(times(u,v),I(100));
 if(s>0?!(u[0]>0n&&v[0]>0n&&q[0]>0n):!(u[1]<0n||v[1]<0n||q[1]<0n))throw Error("strict sign at shifted "+[x,y]);
 const ss=plus(aa,bb),zz=times(aa,bb),D=minus(sqi(times(A2,ss)),times(I(4),times(zz,q0)));
 const lam=sqrtI(over(times(I(2),q0),plus(times(A2,ss),sqrtI(D)))),r=minus(over(I(1),lam),I(1)),ra=absi(r);
 if(ra[1]>=del[0]||ra[0]<=0n)throw Error("strict radial shift guard");
 Vlower+=ra[0]*BigInt(w);if(ra[1]>maxr)maxr=ra[1];
 for(const [i,[u,v]] of LL.entries()){
  const lev=u*x+v*y,M=FS[i];M.set(lev,(M.get(lev)??0)+s*w);
  const L=rI(rat(lev,128)),e=BigInt(Math.abs(u)+Math.abs(v))*E,C=plus(times(lam,L),times(minus(lam,I(1)),[-e,e]));
  const lo=vmin([L[0],C[0]]),hi=vmax([L[1],C[1]]);SW[i].push([lo,w],[hi,-w]);
 }
}
if(FS.some(M=>[...M.values()].some(x=>x)))throw Error("old exact fibres");
const cc=SW.map(A=>{
 A.sort((x,y)=>x[0]<y[0]?-1:x[0]>y[0]?1:0);
 let max=0,c=0;for(let i=0;i<A.length;){let j=i;while(j<A.length&&A[j][0]===A[i][0])c+=A[j++][1];if(c>max)max=c;i=j;}
 return max;
});

if(cc.some(z=>z!==1)||16n*Vlower<=5n*S)throw Error("explicit equal disk CDF cap");
console.log(JSON.stringify({unitOrbits:COL.length,sites:SUB.length,overlaps:cc,strictVLower:"5/16",strictBUpper:"16/5",diskRadius:"2^-13",collar:"1/100",symmetricDifference:"pi/2^20"}));
