"use strict";
// Exact pair-mask incidence census. No geometric or slope parameters.
const range=n=>Array.from({length:n},(_,i)=>i);
function perm(a){const out=[];(function f(p=[],r=a){if(!r.length){out.push(p);return;}for(let i=0;i<r.length;i++)f([...p,r[i]],r.filter((_,j)=>i!==j));})();return out;}
function all(n,k){
 let out=[];
 function walk(i,P,used){if(P.length===k){out.push({P,f:range(n).filter(q=>!P.some(([j,l])=>j===q)),g:range(n).filter(q=>!(used>>q&1))});return;}
 if(n-i<k-P.length)return;walk(i+1,P,used);for(let j=0;j<n;j++)if(!(used>>j&1))walk(i+1,[...P,[i,j]],used|1<<j);}
 walk(0,[],0);return out;
}
function canon2(n,r,pool){
 const m=range(n-r).map(i=>i+r),u=range(r),Q=[];
 for(const f of perm(u))for(const g of perm(u))for(const p of perm(m))Q.push([[...f,...p],[...g,...p]]);
 const seen=new Set(),out=[];
 for(const a of pool){let best="";for(const [f,g] of Q){const s=a.P.map(([x,y])=>f[x]*n+g[y]).sort((i,j)=>i-j).join(",");if(!best||s<best)best=s;}
 if(!seen.has(best)){seen.add(best);out.push(a);}}
 return out;
}
function product(xs){let out=[[]];for(const x of xs)out=out.flatMap(o=>x.map(a=>[...o,a]));return out;}
function run(N){
 const rep=N.length===2,off=N.map((_,i)=>N.slice(0,i).reduce((a,b)=>a+b,0)),r=N.map((_,i)=>rep&&i?2:1);
 const P0=N.map((n,i)=>[{P:range(n-r[i]).map(x=>[x+r[i],x+r[i]]),f:range(r[i]),g:range(r[i])}]),
 P2=N.map((n,i)=>all(n,n-r[i])),P1=P2.map((P,i)=>canon2(N[i],r[i],P));
 const lone=N.indexOf(3),P3=N.map((n,i)=>(rep?(i===0?n===3:n===5):i===lone)?all(n,1):[{P:[],f:range(n),g:range(n)}]);
 function group(B){let mask=0n;for(const C of B)for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){const x=Math.min(C[i],C[j]),y=Math.max(C[i],C[j]);mask|=1n<<BigInt(x*14+y);}return mask;}
 const take=(t,Q)=>Q.flatMap((q,i)=>q[t].map(j=>off[i]+j+(t==="g"?7:0))),
 eq=Q=>Q.flatMap((q,i)=>q.P.map(([a,b])=>[off[i]+a,off[i]+b+7]));
 function split(Q){const f=take("f",Q),g=take("g",Q);return group([[g[0],...f.slice(1)],[f[0],...g.slice(1)],...eq(Q)]);}
 const L=[P0,P1,P2].map(P=>product(P).map(split)),L3=[];
 for(const Q of product(P3)){
  const f=take("f",Q),g=take("g",Q);
  const opts=a=>rep?a.flatMap((x,i)=>a.slice(i+1).map(y=>[x,y])):[[a[0],a[2]],[a[0],a[3]],[a[1],a[2]],[a[1],a[3]]];
  const f0=f.slice(2),g0=g.slice(2);
  for(const a of opts(f0))for(const b of opts(g0))L3.push(group([[g[0],...a],[g[1],...f0.filter(x=>!a.includes(x))],[f[0],...b],[f[1],...g0.filter(x=>!b.includes(x))],...eq(Q)]));
 }
 let pairs=0,triples=0,complete=0;const a=L[0][0];
 for(const b of L[1]){if(a&b)continue;pairs++;
 for(const c of L[2]){if((a|b)&c)continue;triples++;
 for(const d of L3)if(!((a|b|c)&d))complete++;}}
 const target=N.length===3?[28,172,0]:N[0]===3?[23,1036,0]:[31,2778,0];
 if([pairs,triples,complete].join()!==target.join())throw Error(JSON.stringify({N,pairs,triples,complete}));
 console.log(JSON.stringify({N,lists:[...L.map(x=>x.length),L3.length],pairs,triples,complete}));
}
for(const N of [[3,2,2],[2,3,2],[3,4],[2,5]])run(N);
