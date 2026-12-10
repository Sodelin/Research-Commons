"use strict";
const abs=a=>a<0n?-a:a,gcd=(a,b)=>b?gcd(b,a%b):abs(a),lcm=(a,b)=>a/gcd(a,b)*b;
function rat(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("division zero");if(!a)return[0n,1n];if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];}
const add=([a,b],[c,d])=>rat(a*d+c*b,b*d),neg=([a,b])=>[-a,b],sub=(a,b)=>add(a,neg(b)),mul=([a,b],[c,d])=>rat(a*c,b*d),div=([a,b],[c,d])=>rat(a*d,b*c),sum=A=>A.reduce(add,rat(0));
const choose=(n,k)=>{if(k<0||k>n)return 0n;let z=1n;for(let i=1;i<=k;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;};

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

function family(u,t){
 const A=add(u,mul(rat(2),t)),B=add(u,t),C=u,D=t;
 const quarter=V=>{const out=[];for(let j=0;j<4;j++){out.push(V);V=[neg(V[1]),V[0]];}return out;};
 return [quarter([neg(A),C]).concat(quarter([neg(B),neg(D)])),quarter([neg(A),D]).concat(quarter([neg(B),neg(C)]))];
}
function certBall(C,R,positive){
 const D=[neg(R),R],Rs=mul(R,R);
 let nodes=0,depth=0;
 function rec(P,d){
  nodes++;depth=Math.max(depth,d);
  if(cmp(add(sqi(P[0])[0],sqi(P[1])[0]),Rs)>0)return true;
  const T=P.map((a,i)=>ai(a,pt(C[i]))),[a,b]=ab(...T),Q=qm(a,b);
  if(positive&&safe(...T)&&sgn(Q[0])>0)return true;
  if(!positive&&([a,b].some(I=>cmp(sqi(I)[0],A2)>0)||sgn(Q[1])<0))return true;
  if(d===40)throw Error("unproved ball classification");
  const j=d%2,[lo,hi]=P[j],mid=mul(add(lo,hi),rat(1,2));
  return [[lo,mid],[mid,hi]].every(I=>{const T=P.slice();T[j]=I;return rec(T,d+1);});
 }
 return {ok:rec([D,D],0),nodes,depth};
}
function gapWitness(){
 const T=family(rat(63,32),rat(31,32)),R=rat(51,500),rad=rat(1,500),U=T.flat();
 const proj=(X,a,b)=>X.map(([x,y])=>add(mul(rat(a),x),mul(rat(b),y))).sort(cmp).map(u=>u.join('/')).join(',');
 for(const [a,b] of [[1,0],[0,1],[2,1],[-1,2]])if(proj(T[0],a,b)!==proj(T[1],a,b))throw Error("old mismatch");
 for(let i=0;i<U.length;i++)for(let j=0;j<i;j++){
  const z=U[i].map((x,k)=>sub(x,U[j][k]));
  if(cmp(sum(z.map(x=>mul(x,x))),mul(rat(4),mul(rad,rad)))<=0)throw Error("ball collision");
 }
 const check=T.map((W,k)=>[W[0],W[4]].map(C=>certBall(C,R,k===0)));
 return check;
}

const got=gapWitness();
if(JSON.stringify(got)!=="[[{\"ok\":true,\"nodes\":489,\"depth\":19},{\"ok\":true,\"nodes\":1,\"depth\":0}],[{\"ok\":true,\"nodes\":167,\"depth\":17},{\"ok\":true,\"nodes\":99,\"depth\":15}]]")throw Error("Deformed strict-gap witness changed");
console.log(JSON.stringify(got));
