function main(){

function kit(p,c,kmax){
 const kids=[Array(p-c).fill(0).concat(1),Array(p*c).fill(0)],E=[Array.from({length:p-c},(_,i)=>i),Array.from({length:p*c},(_,i)=>p-c+i)];
 const gcd=(a,b)=>b?gcd(b,a%b):a,g=gcd(p,c),L=[E.map(x=>x.length)],P=[null];
 for(let t=1;t<=kmax;t++){const b=kids.map(ch=>{let x=0;return ch.map(a=>{const r=x;x+=L[t-1][a];return r;})});P.push(b);L.push(kids.map(ch=>ch.reduce((n,a)=>n+L[t-1][a],0)));}
 const S=(xs,t)=>{for(let k=0;k<t;k++)xs=xs.flatMap(x=>kids[x]);return xs;}
 function run(k,q){const memo=Array.from({length:k+1},()=>new Map());
  function J(l,u,v,d){if(d>=L[l][u]||-d>=L[l][v])return null;if(d%g**(l+1)!==0)throw Error("grid");if(u>v||u===v&&d<0){const a=J(l,v,u,-d);return a.map((_,r)=>a[((r-d)%q+q)%q]);}if(u===v&&d===0)return Array(q).fill(0);const key=[u,v,d].join();let a=memo[l].get(key);if(a)return a;a=Array(q).fill(0);memo[l].set(key,a);
   if(l===0){for(let i=Math.max(0,d);i<Math.min(E[u].length,d+E[v].length);i++)if(E[u][i]!==E[v][i-d])a[i%q]++;return a;}
   for(let i=0;i<kids[u].length;i++)for(let j=0;j<kids[v].length;j++){const x=P[l][u][i],y=P[l][v][j],b=J(l-1,kids[u][i],kids[v][j],d+y-x);if(b)for(let r=0;r<q;r++)a[(r+x)%q]+=b[r];}return a;}
  const H=Array(q).fill(0);let x=0;
  for(const u of [0,1]){let y=0;for(const v of [1,0]){const a=J(k,u,v,y-x);if(a)for(let r=0;r<q;r++)H[(x+r)%q]+=a[r];y+=L[k][v];}x+=L[k][u];}
  return {N:x,H,states:memo.map(x=>x.size),total:memo.reduce((x,y)=>x+y.size,0)};}
 function literal(k,q){const X=S([0,1],k).flatMap(u=>E[u]),Y=S([1,0],k).flatMap(u=>E[u]),H=Array(q).fill(0);for(let i=0;i<X.length;i++)if(X[i]!==Y[i])H[i%q]++;return H;}
 return {run,literal};
}
let result=[],cells=0;
for(const [p,c,m,last] of [[4,2,8,21],[3,2,8,21],[6,3,6,12]]){
 const a=kit(p,c,last);
 for(let k=0;k<=m;k++)for(const q of [1,2,3,5,7]){const h=a.run(k,q).H;if(h.join()!==a.literal(k,q).join())throw Error([p,c,k,q]);cells+=q;}
 result.push({p,c,last,...a.run(last,3)});
}
return {result,cells};
}
console.log(JSON.stringify(main(),null,2));
