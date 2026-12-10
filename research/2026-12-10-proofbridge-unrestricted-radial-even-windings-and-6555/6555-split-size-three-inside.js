"use strict";
const rg=n=>Array.from({length:n},(_,i)=>i);
function comps(n,k){if(!k)return n===0?[[]]:[];return rg(n+1).flatMap(i=>comps(n-i,k-1).map(a=>[i,...a]));}
function inds(reps,suc){
 const [P,Q]=reps;
 let k=0,a=k++,b=P?a:k++,h=k++,c=suc===1?h:k++,d=Q?c:suc===2?h:k++,H=k++;
 return [a,b,h,c,d,H,k];
}
function test(reps,suc){
 const [a,b,h,c,d,H,n]=inds(reps,suc),P=[[a,b],[h]],p=[[h],[a,b]],Q=[[c,d],[H]],q=[[H],[c,d]],X=[[a,b,H],[c,d,h]],k=suc===1?d:c;
 const D=[["P4",[P,P,p,q]],["Q4",[Q,q,q,P]],["X",[X]]];
 if(suc)D.push(["PT",[P,P,[[H],[a,b,k]]]],["QT",[q,q,[[a,b,k],[H]]]]);
 const survivors=[];
 for(const m of comps(4,n)){
  const F=m.slice(),G=m.slice();[a,b,H].forEach(x=>F[x]++);[c,d,h].forEach(x=>G[x]++);
  const N=[...F,...G];
  for(let i=0;i<D.length;i++)for(let j=i;j<D.length;j++)for(let l=j;l<D.length;l++){
   if([i,j,l].filter(k=>D[k][0]==="X").length>1)continue;
   const V=[[P,q],D[i][1],D[j][1],D[l][1]],R=rg(2*n).map(()=>rg(2*n).map(()=>0));let ok=true;
   for(const B of V){
    const f=F.slice(),g=G.slice();
    for(const [p,q] of B){
     p.forEach(x=>f[x]--);q.forEach(x=>g[x]--);
     const t=[...p,...q.map(i=>n+i)].sort((a,b)=>a-b);
     for(let j=0;j<t.length;j++)for(let i=0;i<j;i++)R[t[i]][t[j]]++;
    }
    for(let i=0;i<n;i++){if(f[i]<0||f[i]!==g[i])ok=false;R[i][n+i]+=f[i];}
   }
   for(let i=0;i<2*n;i++)for(let j=i;j<2*n;j++)if(R[i][j]>(i===j?N[i]*(N[i]-1)/2:N[i]*N[j]))ok=false;
   if(ok)survivors.push([m,D[i][0],D[j][0],D[l][0],F,G]);
  }
 }
 return {reps,suc,idx:[a,b,h,c,d,H],survivors};
}
const S=[];
for(const P of [0,1])for(const Q of [0,1])for(let suc=0;suc<=(Q?1:2);suc++)S.push(test([P,Q],suc));
if(S.length!==10||S.some(r=>r.survivors.length))throw Error(JSON.stringify(S));
console.log(JSON.stringify(S));
