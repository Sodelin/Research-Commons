"use strict";
const rg=n=>Array.from({length:n},(_,i)=>i);
const add=(a,b)=>a.map((x,i)=>x+b[i]), mul=(a,v)=>a.map(x=>x*v);
const len=a=>a.reduce((s,x)=>s+Math.abs(x),0),sum=a=>a.reduce((s,x)=>s+x,0);
const parts=(n,arr=[])=>arr.length===n?[arr]:rg(Math.max(-1,...arr)+2).flatMap(k=>parts(n,[...arr,k]));
const comps=(n,k)=>k===0?(n===0?[[]]:[]):rg(n+1).flatMap(i=>comps(n-i,k-1).map(a=>[i,...a]));
function run(raw,anchor){
 const tags=[...new Set(raw)],v=raw.map(x=>tags.indexOf(x)),[a,b,h,c,d,H]=v,n=tags.length;
 if(h===a||h===b||H===a||H===b||H===c||H===d||h===H&&(a===c||a===d||b===c||b===d))return null;
 const T=(x,y,z)=>{const r=Array(n).fill(0);r[x]++;r[y]++;r[z]--;return r;};
 const p=T(a,b,h),q=T(c,d,H);
 if(p.join()===q.join())return null;
 const G=v=>[v.flatMap((x,i)=>Array(Math.max(x,0)).fill(i)),v.flatMap((x,i)=>Array(Math.max(-x,0)).fill(i))];
 const [t,u]=anchor?[q,p]:[p,q],D=[],six=[G(t),G(mul(t,-1))];const group=(N,A)=>D.push({N,B:A.map(G)});
 group("M",[p,mul(p,-1),q,mul(q,-1)]);group("S",[u,u,mul(u,-1),mul(u,-1)]);
 for(const i of [-1,1])for(const j of [-1,1]){
  const aa=mul(p,i),bb=mul(q,j),c=mul(add(aa,bb),-1);
  if(len(c)===4)group("C"+(i===1?"+":"-")+(j===1?"+":"-"),[aa,bb,c]);
 }
 for(const j of [-1,1]){const c=add(p,mul(q,j));if(len(c)===4)group(j<0?"B":"T",[c,mul(c,-1)]);}
 const good=[];
 function feasible(N,S){
 const W=rg(2*n).map(()=>rg(2*n).map(()=>0)),M=[...N,...N];
 for(const R of S){
   const U=N.slice(),V=N.slice();
   for(const [F,G] of R){
    F.forEach(x=>U[x]--);G.forEach(x=>V[x]--);
    const E=[...F,...G.map(x=>n+x)].sort((x,y)=>x-y);for(let j=0;j<E.length;j++)for(let i=0;i<j;i++)W[E[i]][E[j]]++;
   }
   for(let x=0;x<n;x++){if(U[x]<0||U[x]!==V[x])return false;W[x][x+n]+=U[x];}
 }
 return W.every((R,i)=>R.every((a,j)=>a<=(i===j?M[i]*(M[i]-1)/2:M[i]*M[j])));
 }
 for(const N of comps(7,n)) {
   for(let i=0;i<D.length;i++)for(let j=i;j<D.length;j++)for(let k=j;k<D.length;k++){
    const w=[D[i],D[j],D[k]],K=w.map(q=>q.N);
    if(["B","T","S"].some(x=>K.filter(y=>x===y).length>1))continue;
    if(feasible(N,[six,...w.map(c=>c.B)]))good.push({N,K,B:w.map(x=>x.B),six});
   }
 }
 return {raw,v,anchor,good};
}
const rows=[];
for(const A of parts(4)){
 // A orders the equality classes of four light slots; h,H fresh unless h
 // is a higher-root light, and h=H is separately possible.
 const f=Math.max(...A)+1, cases=[[A[0],A[1],f,A[2],A[3],f],[A[0],A[1],f,A[2],A[3],f+1]];
 for(const h of new Set(A.slice(2)))if(h!==A[0]&&h!==A[1])cases.push([A[0],A[1],h,A[2],A[3],f]);
 for(const v of cases)for(let i=0;i<2;i++){const r=run(v,i);if(r)rows.push(r);}
}
const R=rows.filter(r=>r.good.length).map(r=>({v:r.v,anchor:r.anchor,K:r.good.map(x=>[x.N,x.K]),sample:r.good[0]}));
if(rows.length!==62||R.length!==4||JSON.stringify(R.map(r=>r.K))!==
 JSON.stringify([[[[3,2,2],["M","M","S"]]],[[[2,3,2],["C-+","C+-","B"]],[[3,2,2],["M","M","M"]]],[[[3,2,2],["M","M","S"]]],[[[2,3,2],["C-+","C+-","B"]],[[3,2,2],["M","M","M"]]]]))throw Error(JSON.stringify(R));
console.log(JSON.stringify({total:rows.length,nonzero:R}));