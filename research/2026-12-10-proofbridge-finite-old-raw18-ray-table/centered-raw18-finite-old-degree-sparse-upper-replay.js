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
function certND(P,N,maxDepth=36){
 let nodes=0,depth=0,seenNegative=false;
 const corners=indices(N).filter(v=>v.every((x,j)=>!x||x===N[j])).map(v=>flatten(v,N));
 function rec(P,d){nodes++;depth=Math.max(depth,d);if(P.every(x=>x>0n))return true;if(corners.some(i=>P[i]<0n)){seenNegative=true;return false;}if(d===maxDepth)return false;return splitND(P,N,d%N.length).every(C=>rec(C,d+1));}
 const ok=rec(P,0);return{ok,nodes,depth,seenNegative};
}

const A2=rat(441,4),zero=rat(0);const sgn=x=>x[0]>0n?1:x[0]<0n?-1:0;
const cmp=(a,b)=>sgn(sub(a,b));
const min=A=>A.reduce((a,b)=>cmp(a,b)<=0?a:b),max=A=>A.reduce((a,b)=>cmp(a,b)>=0?a:b);
const dec=(a,b=1)=>rat(a,b),pt=x=>[x,x],PI=(x,y)=>[x,y];
const ai=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],ni=a=>[neg(a[1]),neg(a[0])],si=(a,b)=>ai(a,ni(b));
const mi=(a,b)=>{const C=a.flatMap(x=>b.map(y=>mul(x,y)));return[min(C),max(C)];};
const sc=(n,a)=>mi(pt(n),a);
const sqi=([a,b])=>{const aa=mul(a,a),bb=mul(b,b);return [sgn(a)*sgn(b)<=0?zero:min([aa,bb]),max([aa,bb])];};
const qm=(a,b)=>si(mi(si(pt(A2),sqi(a)),si(pt(A2),sqi(b))),pt(rat(100)));
const ab=(x,y)=>[ai(sc(rat(3),x),y),si(x,sc(rat(3),y))];
const qt=(x,y)=>qm(...ab(x,y));
const safe=(x,y)=>ab(x,y).every(a=>cmp(sqi(a)[1],A2)<0);
const strict=(f,t)=>t>0?sgn(f[0])>0:sgn(f[1])<0;
function triC(k,l,r,y){
 if(k===1)return [sc(rat(1,5),ai(sc(rat(4),l),r)),ai(y,sc(rat(2,5),si(l,r)))];
 return[r,ai(y,sc(rat(1,2),si(r,l)))];
}
function brackets(k){
 const E=k===1?[[-122299,-122298],[-30779,-30778],[38777,38778]]:[[-237669,-237668],[-26903,-26901],[32821,32822]];
 const [[y0,y1],L,R]=E.map(([a,b],i)=>[rat(a,i?10000:100000),rat(b,i?10000:100000)]);
 const Y=[y0,y1];
 if(![L,R].every(I=>safe(I,Y)))throw Error("shape guard");
 for(const [k,[u,v]] of [[0,L],[1,R]])if(!strict(qt(pt(u),Y),k?1:-1)||!strict(qt(pt(v),Y),k?-1:1))throw Error("fiber bracket");
 const C=triC(k,L,R,Y);
 if(!safe(...C))throw Error("third vertex shape guard");
 const root=(Y,L,s)=>{
   let [a,b]=L;
   for(let i=0;i<30;i++){
    const m=mul(add(a,b),rat(1,2)), f=qt(pt(m),pt(Y))[0];
    if(sgn(f)===0)return [m,m];
    if(sgn(f)===s)a=m;else b=m;
   }
   return [a,b];
 };
 const side=Y.map(t=>qt(...triC(k,root(t,L,-1),root(t,R,1),pt(t))));
 if(!(strict(side[0],-1)&&strict(side[1],1)||strict(side[0],1)&&strict(side[1],-1)))throw Error("no triangle IVT");
 const q=k===1?[
  [0,1,Y],
  [-2,-1,ni(ai(sc(rat(2),L),Y))],
  [1,-2,si(R,sc(rat(2),Y))]
 ]:[
  [0,-1,ni(Y)],
  [1,0,R],
  [-1,2,si(sc(rat(2),Y),L)]
 ];
 // Strict sign of edge halfspaces can be audited directly from these coordinate boxes.
 return q;
}
function square(which){
 const a=which?rat(65019,10000):rat(26106,10000),b=which?rat(65020,10000):rat(26107,10000);
 const f=t=>which?qm(pt(mul(rat(6,5),t)),pt(mul(rat(8,5),t))):qm(pt(mul(rat(4),t)),pt(mul(rat(2),t)));
 if(!strict(f(a),1)||!strict(f(b),-1))throw Error("square bracket");
 const V=which?[[2,1],[-1,2],[-2,-1],[1,-2]]:[[1,0],[0,1],[-1,0],[0,-1]];
 return V.map(([x,y])=>[x,y,[a,b]]);
}
function guards(){
 const P=[square(false),square(true)];
 for(let i=1;i<=2;i++){let T=brackets(i);for(let j=0;j<4;j++){P.push(T);T=T.map(([x,y,J])=>[-y,x,J]);}}
 return P;
}

function prune(P,G){
 const [x,y]=P.slice(1);
 if([[2,1],[-1,2],[-2,-1],[1,-2]].some(([u,v])=>cmp(ai(sc(rat(u),x),sc(rat(v),y))[0],rat(42,5))>0))return true;
 for(const polygon of G){
  let inCount=0,outCount=0;
  for(const [u,v,[lo,hi]] of polygon){
   const I=ai(sc(rat(u),x),sc(rat(v),y));
   if(cmp(I[1],lo)<0)inCount++;
   else if(cmp(I[0],hi)>0)outCount++;
  }
  if(inCount===polygon.length||outCount>=2)return true;
 }
 return false;
}

function mixedShapeW(){
 const n=14,R=make(n),N=[n,n],P=Array.from({length:(n+1)**2},()=>rat(0));
 const pa=(a,k)=>BigInt(a)**BigInt(k), specs=[[4,-2,384n],[2,4,384n],[3,1,42n],[1,-3,42n]], normal=384n*20n**7n;
 const H=Array.from({length:n+1},(_,k)=>sum(specs.map(([u,v,w])=>rat(w*pa(u,n-k)*pa(v,k),normal))));
 for(let j=0;j<=n;j+=2)for(let y=0;y<=j;y++)P[flatten([j-y,y],N)]=sum(H.map((h,k)=>mul(h,R[j][k][y])));
 return P;
}
function shapeCert(W,G,margin=0){
 const N=[14,14],L=rat(13053,5000),U=rat(26107,10000),C=rat(21,5),B=[[L,C],[neg(U),U]];
 W=W.slice();W[0]=sub(W[0],rat(margin));let nodes=0,depth=0,positive=0,masked=0;
 function rec(P,B,d){nodes++;depth=Math.max(depth,d);if(G&&prune([[rat(0),rat(0)],...B],G)){masked++;return true;}
  if(P.every(x=>x>0n)){positive++;return true;}
  if(d>=26||nodes>3000)return false;const j=d%2,[a,b]=B[j],c=mul(add(a,b),rat(1,2));
  return splitND(P,N,j).every((p,i)=>{const V=B.slice();V[j]=i?[c,b]:[a,c];return rec(p,V,d+1);});}
 const ok=rec(bernND(W,N,B.map(r=>r[0]),B.map(r=>r[1])),B,0);
 return {ok,nodes,depth,positive,masked};
}

const pw=(A,n)=>{let C=[rat(1)];while(n--)C=conv(C,A);return C;};
function shapeCandidateW(k,v){
 const n=14,R=make(n),N=[n,n],P=Array.from({length:(n+1)**2},()=>rat(0));
 let F=Array.from({length:19},()=>rat(0));
 for(let j=2*k;j<=18-2*k;j+=2){
  const C=conv(pw([rat(3),rat(1)],18-j),pw([rat(1),rat(-3)],j));
  const w=rat(v===0?choose(9-2*k,(j-2*k)/2):choose(18,j));
  F=F.map((a,i)=>add(a,mul(w,C[i])));
 }
 const H=D(F),norm=rat(1,1n<<30n);
 for(let j=0;j<=n;j+=2)for(let y=0;y<=j;y++)P[flatten([j-y,y],N)]=mul(norm,sum(H.map((h,k)=>mul(div(h,rat(choose(n,k))),R[j][k][y]))));
 return P;
}


function smallTemplate(k){
 const t0=[0,2,4,5].slice(0,k).map(BigInt);
 const TT=Array.from({length:k},(_,j)=>t0.map(t=>rat(t**BigInt(2*j)+t**BigInt(18-2*j))));
 const WW=mat(invert(TT),Array.from({length:k},()=>rat(-2)));
 const Q=Array.from({length:19},(_,j)=>{
  if(j%2)return rat(0);
  const val=add(rat(2),sum(t0.map((v,i)=>mul(WW[i],rat(v**BigInt(j)+v**BigInt(18-j))))));
  return mul(rat(2n*choose(18,j)),val);
 });
 if(Q.slice(0,2*k).some(a=>a[0]!==0n)||Q.slice(-2*k).some(a=>a[0]!==0n))throw Error("shape top order");
 let F=Array.from({length:19},()=>rat(0));for(let j=2*k;j<=18-2*k;j+=2){
  const C=conv(pw([rat(3),rat(1)],18-j),pw([rat(1),rat(-3)],j));
  F=F.map((a,i)=>add(a,mul(Q[j],C[i])));
 }
 const n=14,R=make(n),N=[n,n],P=Array.from({length:(n+1)**2},()=>rat(0)),H=D(F),Z=rat(1,1n<<30n);
 for(let j=0;j<=n;j+=2)for(let y=0;y<=j;y++)P[flatten([j-y,y],N)]=mul(Z,sum(H.map((h,k)=>mul(div(h,rat(choose(n,k))),R[j][k][y]))));
 return [P,WW];
}

const expected=[[37,10,11,8],[43,12,13,9],[87,14,25,19]],G=guards();
const got=[2,3,4].map(k=>{const [W,z]=smallTemplate(k);return {coef:z.map(a=>a.join("/")),receipt:shapeCert(W,G,0)};});
if(got.some(({receipt:r},i)=>!r.ok||[r.nodes,r.depth,r.positive,r.masked].some((x,j)=>x!==expected[i][j])))throw Error("sparse degree-capped ray design");
console.log(JSON.stringify(got));
