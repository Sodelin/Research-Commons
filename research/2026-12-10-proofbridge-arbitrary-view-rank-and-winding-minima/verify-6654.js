"use strict";
const z=0n,one=1n;
const V=(a,b,c,d)=>[a,b,c,d], add=(a,b,k=1n)=>a.map((x,i)=>x+k*b[i]),sub=(a,b)=>add(a,b,-1n),M=(x,k)=>x.map(y=>y*k),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;}
function prim(a){let d=a.reduce(gcd,0n);if(!d)return a;if(a.find(x=>x)<0n)d=-d;return a.map(x=>x/d);}
let report=[];
for(const [num,den] of [[4,1],[1,4]]){
const n=BigInt(num),d=BigInt(den),X=[V(z,z,z,z),V(one,z,z,z),V(one,one,z,z),V(one,one,one,z)],A=X[1],C=V(z,z,one,z),H=V(z,z,z,d),Z=V(z,z,z,z),m=M(A,-n),U=add(H,A,d);
const lows=[Z,add(m,C,d)],highs=[H,add(U,C,-n)],ps=[[1,2],[1,3],[2,3]];
let T=[0,0,0,0,0,0],hit=[];
for(const I of ps)for(const J of ps){
 if(I===J)continue;
 let Y=Array(5);Y[0]=m;Y[4]=U;Y[I[0]]=lows[0];Y[I[1]]=highs[0];
 let eq=null;for(const [k,v] of [[J[0],lows[1]],[J[1],highs[1]]])if(Y[k])eq=sub(Y[k],v);else Y[k]=v;
 const j=eq.findIndex(x=>x!==0n),sg=eq[j]>0n?1n:-1n,f=eq[j]*sg;
 const reduce=L=>L.flatMap((x,i)=>i===j?[]:[f*x-sg*L[j]*eq[i]]);
 const tests=[reduce(A),reduce(V(z,one,z,z)),reduce(C),...Y.slice(1).map((y,i)=>reduce(sub(y,Y[i])))];
 const grid=[];
 for(let i=0;i<4;i++)for(let k=0;k<5;k++){
 const lower=i===0?I[0]:i===3?J[0]:0, upper=i===0?I[1]:i===3?J[1]:4;
 if(k>=lower&&k<=upper)grid.push([i,k,k===lower||k===upper]);}
 const drops=grid.length===14?[-1]:grid.flatMap((a,i)=>a[2]?[]:[i]);
 for(const drop of drops){
 T[0]++;const g=grid.filter((_,i)=>i!==drop);
 if(g.length!==14)throw Error("size");
 const W=[-d,n].map(s=>g.map(([r,k])=>reduce(add(Y[k],X[r],s))));
 const lines=new Map();for(const vals of W)for(let i=0;i<vals.length;i++)for(let j=0;j<i;j++){const q=prim(sub(vals[i],vals[j]));if(q.some(Boolean))lines.set(q.join(","),q);}
 const LS=[...lines.values()];T[1]+=LS.length;
 function check(stage,p,guard){
  if(p.every(x=>x===6)){T[4]++;if(hit.length<5)hit.push({stage,I,J,drop,guard:guard.map(String)});}
  else if(p.every(x=>x<=6))T[5]++;
 }
 check("generic",W.map(v=>new Set(v.map(x=>x.join(","))).size),[]);
 for(const L of LS)check("line",W.map(v=>v.filter((x,i)=>!v.slice(0,i).some(y=>cross(sub(x,y),L).every(q=>!q))).length),L);
 const points=new Map();for(let i=0;i<LS.length;i++)for(let j=0;j<i;j++){
  let p=prim(cross(LS[i],LS[j]));if(!p.some(Boolean))continue;points.set(p.join(","),p);
 }
 T[2]+=points.size;
 for(const p0 of points.values()){let p=p0;if(tests.every(x=>dot(x,p)<0n))p=M(p,-1n);if(!tests.every(x=>dot(x,p)>0n))continue;T[3]++;
 check("point",W.map(v=>new Set(v.map(x=>String(dot(x,p)))).size),p);
 }
 }
}
if(T.join(",")!=="30,1874,31270,2265,0,28"||hit.length)throw Error(JSON.stringify({num,den,T,hit}));
report.push({num,den,T,hit});
}
console.log(JSON.stringify(report));
