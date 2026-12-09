function main(){

const mod=(a,q)=>((a%q)+q)%q;
function test(p,c,D,kmax){
 const kids=[Array(p-c).fill(0).concat(1),Array(p*c).fill(0)],E=[Array.from({length:p-c},(_,i)=>i),Array.from({length:p*c},(_,i)=>p-c+i)],L=[[E[0].length,E[1].length]],P=[null];
 for(let j=1;j<=kmax;j++){let z=[],len=[];for(const C of kids){let x=0;z.push(C.map(u=>{let t=x;x+=L[j-1][u];return t;}));len.push(x);}P.push(z);L.push(len);}
 const zero=()=>[0n,0n,0n,0n],S=Array.from({length:kmax+1},()=>new Map());
 function add(a,b,x,y){const h=mod(x+y,3),d=BigInt(x-y);let i=b[0],j=b[1],k=b[2]+d*b[0],l=b[3]+d*b[1];
 if(h===1){[i,j]=[-j,i-j];[k,l]=[-l,k-l];}else if(h===2){[i,j]=[j-i,-i];[k,l]=[l-k,-k];}
 a[0]+=i;a[1]+=j;a[2]+=k;a[3]+=l;
 }
 function terminal(u,v,R,C){const a=zero();for(let i=0;i<E[u].length;i++)for(let j=0;j<E[v].length;j++)if(i-j<=C&&mod(i-j,D)===R&&E[u][i]!==E[v][j])add(a,[1n,0n,0n,0n],i,j);return a;}
 function viable(R,lo,hi){return lo<=hi&&Math.floor((hi-R)/D)>Math.floor((lo-1-R)/D);}
 function G(j,u,v,R){R=mod(R,D);if(!viable(R,1-L[j][v],L[j][u]-1))return zero();const id=[u,v,R].join();if(S[j].has(id))return S[j].get(id);
 let q=zero();if(!j)q=terminal(u,v,R,Infinity);else for(let i=0;i<kids[u].length;i++)for(let l=0;l<kids[v].length;l++){const x=P[j][u][i],y=P[j][v][l];add(q,G(j-1,kids[u][i],kids[v][l],R-x+y),x,y);}
 S[j].set(id,q);return q;}
 function prefix(k,cut,r){const past=Array.from({length:k+1},()=>new Map()),inv=mod(r-cut,D);
 function F(j,u,v,d){const R=mod(d+inv,D),a=L[j][u],b=L[j][v];
  if(d>=a-1)return G(j,u,v,R);
  if(!viable(R,1-b,d))return zero();const id=[u,v,d].join(),T=past[j];if(T.has(id))return T.get(id);
  let q=zero();if(!j)q=terminal(u,v,R,d);else for(let i=0;i<kids[u].length;i++)for(let l=0;l<kids[v].length;l++){const x=P[j][u][i],y=P[j][v][l];add(q,F(j-1,kids[u][i],kids[v][l],d-x+y),x,y);}
  T.set(id,q);return q;}
 const z=zero();let x=0;for(const u of [0,1]){let y=0;for(const v of [1,0]){add(z,F(k,u,v,cut-x+y),x,y);y+=L[k][v];}x+=L[k][u];}
 return [z,past.reduce((t,v)=>t+v.size,0)];
 }
 function band(k,l,h,r){const a=prefix(k,h,r),b=prefix(k,l-1,r);return {value:a[0].map((x,j)=>String(x-b[0][j])),partial:[a[1],b[1]],full:S.map(v=>v.size)};}
 function W(xs,k){for(let j=0;j<k;j++)xs=xs.flatMap(u=>kids[u]);return xs.flatMap(u=>E[u]);}
 function direct(k,l,h,r){const A=W([0,1],k),B=W([1,0],k),v=zero();for(let i=0;i<A.length;i++)for(let j=Math.max(0,i-h);j<=Math.min(B.length-1,i-l);j++)if(A[i]!==B[j]&&mod(i-j,D)===r)add(v,[1n,0n,0n,0n],i,j);return v.map(String);}
 return {band,direct};
}
let checks=0,out=[];
for(const [p,c] of [[4,2],[3,2],[6,3]])for(const D of [2,3,4,7,8,9,27,32,45]){
 const t=test(p,c,D,3);
 for(let k=0;k<=3;k++)for(const [l,h] of [[-53,55],[-20,-1],[0,0],[0,71]])for(const r of [0,1]){
 const y=t.band(k,l,h,r).value;if(y.join()!==t.direct(k,l,h,r).join())throw Error([p,c,D,k,l,h,r]);checks++;}
}
for(const [p,c,D,k] of [[4,2,8192,18],[3,2,59049,20],[6,3,19683,12]]){
 const t=test(p,c,D,k),l=-11*D,h=17*D+123,r=1,outcome=t.band(k,l,h,r),a=t.band(k,l,0,r),b=t.band(k,1,h,r);if(outcome.value.some((x,i)=>BigInt(x)!==BigInt(a.value[i])+BigInt(b.value[i])))throw Error('split');
 out.push({p,c,D,k,...outcome});}
return {checks,out};
}
console.log(JSON.stringify(main(),null,2));
