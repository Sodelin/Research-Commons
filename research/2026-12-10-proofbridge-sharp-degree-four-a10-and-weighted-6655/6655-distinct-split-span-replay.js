"use strict";
const range=n=>Array.from({length:n},(_,i)=>i);
const product=(xs)=>xs.reduce((t,a)=>t.flatMap(o=>a.map(x=>[...o,x])),[[]]);
function perms(a){const out=[];function f(p,r){if(!r.length){out.push(p);return;}for(let i=0;i<r.length;i++)f([...p,r[i]],r.filter((_,j)=>i!==j));}f([],a);return out;}
const bits=range(14).map(i=>range(14).map(j=>1n<<BigInt(14*Math.min(i,j)+Math.max(i,j))));
function weights(S,T,F,G,chart, first=false){
 const lim=chart.length,slots=[...Array(S.length)].map(()=>[]);
 for(let g=0;g<lim;g++)for(let side=0;side<2;side++)for(const t of chart[g][side])slots[side*T+t].push(g);
 const out=[];
 function f(i,B){
  if(i===2*T){
   const m=B.reduce((s,c)=>s|c.reduce((t,x,k)=>t|c.slice(0,k).reduce((u,y)=>u|bits[x][y],0n),0n),0n);
   out.push({B,mask:m});return;
  }
  const k=i%T,sg=i>=T,ids=(sg?G:F)[k],op=(sg?F:G)[k],groups=slots[i];
  if(i<T){
   const P=first?[ids]:perms(ids),chosen=new Set();
   for(const p of P){
    const K=p.slice(0,groups.length).join(',');if(chosen.has(K))continue;chosen.add(K);
    const C=B.map(c=>c.slice());
    for(let j=0;j<groups.length;j++)C[groups[j]].push(p[j]); 
    for(const x of p.slice(groups.length))C.push([x]);
    f(i+1,C);
   }
  }else{
   const open=B.map((a,j)=>j>=lim&&op.includes(a[0])?j:-1).filter(j=>j>=0);
   const P=first?[ids]:perms(ids);
   for(const p of P){
    const C=B.map(c=>c.slice());
    for(let j=0;j<groups.length;j++)C[groups[j]].push(p[j]);
    for(let j=0;j<open.length;j++)C[open[j]].push(p[groups.length+j]);
    f(i+1,C);
   }
  }
 }
 f(0,Array.from({length:lim},()=>[]));
 const unique=new Map(out.map(b=>[b.mask,b]));
 return [...unique.values()];
}
function run(mode){
 const N=mode===0?[3,3,1]:mode===1?[2,4,1]:[2,3,1,1];
 const T=N.length, [x,b,h,H]=T===3?[0,1,1,2]:[0,1,2,3];
 let off=0;const F=N.map(n=>{const a=range(n).map(i=>i+off);off+=n;return a;}),G=F.map(a=>a.map(x=>x+7)),S=[...F,...G];
 const rp=[[x,x],[h]],op=[[h],[x,x]],rq=[[x,b],[H]],oq=[[H],[x,b]];
 const trade=[[b,h],[x,H]], inv=[[x,H],[b,h]];
 const types=[[rp,op],[rq,oq],mode===0?[rp,op,rq,oq]:[rp,oq,trade],mode===0?[rp,op,rq,oq]:[rq,op,inv]];
 const V=types.map((t,i)=>weights(S,T,F,G,t,i===0)),tops=[...V.map(q=>q.length)];
 const tally=[0,0,0]; const ts=[[5,1],[1,5],[-4,1],[-1,4],[4,5],[5,4]]; const ranks=ts.map(()=>({}));
 for(const a of V[0])for(const b of V[1]){if(a.mask&b.mask)continue;tally[0]++;
 for(const c of V[2]){if((a.mask|b.mask)&c.mask)continue;tally[1]++;
 for(const d of V[3]){if((a.mask|b.mask|c.mask)&d.mask)continue;tally[2]++;for(let z=0;z<ts.length;z++){const [n,m]=ts[z],r=rank([a.B,b.B,c.B,d.B],[[1,0],[0,1],[1,1],[m,n]]);ranks[z][r]=(ranks[z][r]||0)+1;if(r!==26)throw Error(JSON.stringify({z,r,groups:[a.B,b.B,c.B,d.B]}));}}}}
 const expected=[[154,1624,256],[212,0,0],[36,0,0]][mode];
 if(tally.join()!==expected.join())throw Error(JSON.stringify({mode,tally}));
 console.log(JSON.stringify({mode,N,tops,tally,ranks}));
}
function rank(B,S){
const p=1009,N=26,R=Array(N).fill(null);
const mod=x=>(x%p+p)%p,inv=a=>{let n=p-2,v=1;while(n){if(n&1)v=v*a%p;a=a*a%p;n>>=1;}return v;};
for(let k=0;k<4;k++)for(const A of B[k])for(let j=1;j<A.length;j++){
 const row=Array(N).fill(0),[x,y]=S[k],a=A[0],b=A[j];
 if(a<13){row[2*a]=mod(x);row[2*a+1]=mod(y);}
 if(b<13){row[2*b]=mod(-x);row[2*b+1]=mod(-y);}
 for(let i=0;i<N;i++){if(!row[i])continue;let u=row[i];if(!R[i]){let m=inv(u);R[i]=row.map(x=>x*m%p);break;}for(let j=i;j<N;j++)row[j]=mod(row[j]-u*R[i][j]);}
}
return R.filter(Boolean).length;
}
for(let i=0;i<3;i++)run(i);