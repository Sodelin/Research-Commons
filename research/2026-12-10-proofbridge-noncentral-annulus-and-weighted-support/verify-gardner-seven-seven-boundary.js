"use strict";
// Standalone Node: pair-mask census, no geometric or slope assumptions.
function all(n,k){
 let out=[];
 function go(i,P,used,mask){if(P.length===k){const f=[],g=[];for(let q=0;q<n;q++){if(!P.find(([j,l])=>j===q))f.push(q);if(!(used>>q&1))g.push(q);}out.push({P,f,g,mask});return;}
 if(n-i<k-P.length)return;
 go(i+1,P,used,mask);
 for(let j=0;j<n;j++)if(i!==j&&!(used>>j&1))go(i+1,[...P,[i,j]],used|1<<j,mask|1<<(n*i+j));}
 go(0,[],0,0);return out;
}
function first(n,k,pool){if(n===3&&k===2)return pool.filter(a=>a.P[0][0]===0&&a.P[0][1]===1&&a.P[1][0]===1&&[0,2].includes(a.P[1][1]));
if(n===4&&k===2)return pool.filter(a=>a.P[0][0]===0&&a.P[0][1]===1&&((a.P[1][0]===1&&[0,2].includes(a.P[1][1]))||(a.P[1][0]===2&&a.P[1][1]===3)));
return pool;}

function perm(n){const out=[];(function f(p=[],r=Array.from({length:n},(_,i)=>i)){if(!r.length){out.push(p);return;}for(let j=0;j<r.length;j++)f([...p,r[j]],r.filter((_,i)=>i!==j));})();return out;}
function canon(N,pool){let keep=[],seen=new Set(),ps=perm(N);
 for(const a of pool){let best="",own=a.P.map(([x,y])=>x*N+y).sort((i,j)=>i-j).join(',');
 for(const p of ps){const z=a.P.map(([x,y])=>p[x]*N+p[y]).sort((i,j)=>i-j).join(',');if(!best||z<best)best=z;}
 if(!seen.has(best)){seen.add(best);keep.push(a);}
 }
 return keep;
}
function product(xs){let out=[[]];for(const x of xs){let next=[];for(const o of out)for(const a of x)next.push([...o,a]);out=next;}return out;}
function run(N,tn,td){
 const rep=N.length===2, off=N.map((_,i)=>N.slice(0,i).reduce((a,b)=>a+b,0)), ts=[0,td,tn], n=19;
 const E=(i,j,s)=>{let v=Array(n).fill(0);const x=k=>(k%7)-1,y=k=>k===0?-1:5+k;if(x(i)>=0)v[x(i)]+=s;if(x(j)>=0)v[x(j)]-=s;if(y(i)>=0)v[y(i)]+=td;if(y(j)>=0)v[y(j)]-=td;return v;};
 const P1=N.map((v,i)=>all(v,v-(rep&&i===1?2:1))), P0=P1.map((p,i)=>canon(N[i],p));
 const lone=N.indexOf(3);
 const P2=N.map((_,i)=> (rep? (i===0?N[0]===3:N[1]===5):i===lone) ? all(N[i],1): [{P:[],f:Array.from({length:N[i]},(_,j)=>j),g:Array.from({length:N[i]},(_,j)=>j)}]);
 const group=(B)=>{let mask=0n;const rows=[];for(const C of B)for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){const x=Math.min(C[i],C[j]),y=Math.max(C[i],C[j]);if(x%7===y%7)return null;mask|=1n<<BigInt(x*14+y);if(j===0)rows.push([C[i],C[0]]);}return{B,mask,rows};};
 function take(t,Q){return Q.flatMap((q,i)=>q[t].map(j=>off[i]+j+(t==="g"?7:0)));}
 function split(Q){
 const f=take("f",Q),g=take("g",Q),eq=Q.flatMap((q,i)=>q.P.map(([a,b])=>[off[i]+a,off[i]+b+7]));
 return group([[g[0],...f.slice(1)],[f[0],...g.slice(1)],...eq]);
 }
 const L0=product(P0).map(split).filter(Boolean); let L1;
 const L2=[];
 function splits4(Q){
 const f=take("f",Q),g=take("g",Q),eq=Q.flatMap((q,i)=>q.P.map(([a,b])=>[off[i]+a,off[i]+b+7]));
 const opts=arr=>{
  if(!rep)return [[arr[0],arr[2]],[arr[0],arr[3]],[arr[1],arr[2]],[arr[1],arr[3]]];
  return arr.flatMap((a,j)=>arr.filter((b,k)=>k>j).map(b=>[a,b]));
 };
 const lf=f.slice(2),lg=g.slice(2);
 for(const a of opts(lf))for(const b of opts(lg)){
 const w=group([[g[0],...a],[g[1],...lf.filter(x=>!a.includes(x))],[f[0],...b],[f[1],...lg.filter(x=>!b.includes(x))],...eq]);
 if(w)L2.push(w);
 }
 }
 product(P2).forEach(splits4); L1=L2;
 let pairs=0,triples=0;
 for(const a of L0)for(const b of L1){
  if(a.mask&b.mask)continue; pairs++;
  for(const c of L2)if(!((a.mask|b.mask)&c.mask))triples++;
 }
 const targets=N.length===3?[4,0]:N[0]===3?[48,0]:[108,0];
 if([pairs,triples].join()!==targets.join())throw Error(JSON.stringify({N,pairs,triples}));
 console.log(JSON.stringify({N,canonicalFirst:L0.length,five:L1.length,pairs,triples}));
}
for(const N of [[3,2,2],[2,3,2],[3,4],[2,5]])run(N,5,1);
