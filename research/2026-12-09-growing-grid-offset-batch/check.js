function main(){

function setup(max){
 const kids=[[0,0,1],Array(8).fill(0)],E=[[0,1],[2,3,4,5,6,7,8,9]],L=[[2,8]],P=[null];
 const mod=(a,q)=>((a%q)+q)%q;
 for(let j=1;j<=max;j++){let z=[],len=[];for(const C of kids){let x=0;z.push(C.map(u=>{let t=x;x+=L[j-1][u];return t;}));len.push(x);}P.push(z);L.push(len);}
 function counter(q){
  const all=Array.from({length:max+1},()=>new Map());let allCalls=0;
  function G(j,u,v,R){
   R=mod(R,q);const a=L[j][u],b=L[j][v];
   if(Math.floor((a-1-R)/q)===Math.floor((-b-R)/q))return 0n;
   const k=[u,v,R].join();const T=all[j];if(T.has(k))return T.get(k);
   let s=0n;allCalls++;
   if(!j){for(let i=0;i<a;i++)for(let z=0;z<b;z++)if(mod(i-z,q)===R&&E[u][i]!==E[v][z])s++;}
   else for(let i=0;i<kids[u].length;i++)for(let z=0;z<kids[v].length;z++)s+=G(j-1,kids[u][i],kids[v][z],R-P[j][u][i]+P[j][v][z]);
   T.set(k,s);return s;
  }
  function query(k,X,Y,C,r){
   const partial=Array.from({length:k+1},()=>new Map()),inv=mod(r-C,q);
   function F(j,u,v,d){
    const a=L[j][u],b=L[j][v],R=mod(d+inv,q);
    if(d<1-b)return 0n;if(d>=a-1)return G(j,u,v,R);
    if(Math.floor((d-R)/q)===Math.floor((-b-R)/q))return 0n;
    const T=partial[j],key=[u,v,d].join();if(T.has(key))return T.get(key);let s=0n;
    if(!j){for(let i=0;i<a;i++)for(let z=0;z<b;z++)if(i-z<=d&&mod(i-z,q)===R&&E[u][i]!==E[v][z])s++;}
    else for(let i=0;i<kids[u].length;i++)for(let z=0;z<kids[v].length;z++)s+=F(j-1,kids[u][i],kids[v][z],d-P[j][u][i]+P[j][v][z]);
    T.set(key,s);return s;
   }
   let s=0n,x=0;for(const u of X){let y=0;for(const v of Y){s+=F(k,u,v,C-x+y);y+=L[k][v];}x+=L[k][u];}
   return {s,partial:partial.reduce((n,m)=>n+m.size,0),full:allCalls};
  }
  function band(k,X,Y,l,h,r){const a=query(k,X,Y,h,r),b=query(k,X,Y,l-1,r);return {value:String(a.s-b.s),partial:[a.partial,b.partial],full:b.full};}
  return {band};
 }
 function W(xs,k){for(let j=0;j<k;j++)xs=xs.flatMap(u=>kids[u]);return xs.flatMap(u=>E[u]);}
 function literal(k,X,Y,l,h,r,q){const A=W(X,k),B=W(Y,k);let s=0n;for(let i=0;i<A.length;i++)for(let j=Math.max(0,i-h);j<=Math.min(B.length-1,i-l);j++)if(mod(i-j,q)===r&&A[i]!==B[j])s++;return String(s);}
 return {counter,literal,L};
}
const a=setup(21),V=[];let n=0;
for(const q of [1,2,4,8,16,32,64,128,256,512]){const b=a.counter(q);
for(let k=0;k<=3;k++)for(const [l,h] of [[-79,70],[-13,-1],[0,24],[3,159]])for(const r of [...new Set([0,1%q,(q-1)%q])]){
const X=[0,1],Y=[1,0],s=b.band(k,X,Y,l,h,r).value;if(s!==a.literal(k,X,Y,l,h,r,q))throw Error([q,k,l,h,r,s]);n++;}}
for(const [k,q,X,Y,l,h,r] of [[11,8192,[1],[0],0,511*8192,0],[21,4096,[0,1],[1,0],-655360000,655360000,0],[18,8192,[0,1],[1,0],-75000,85000,1]]){
 const c=a.counter(q),b=c.band(k,X,Y,l,h,r),m=Math.floor((l+h)/2),x=c.band(k,X,Y,l,m,r),y=c.band(k,X,Y,m+1,h,r);if(BigInt(b.value)!==BigInt(x.value)+BigInt(y.value))throw Error("split");
 V.push({k,q,X,Y,l,h,r,...b});
}
return {n,V};
}
console.log(JSON.stringify(main(),null,2));
