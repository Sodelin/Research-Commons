"use strict";
const p=1009, m=x=>(x%p+p)%p;const I=Array(p).fill(0);I[1]=1;for(let a=2;a<p;a++)I[a]=m(-Math.floor(p/a)*I[p%a]);
function put(R,v){v=v.map(m);for(let j=0;j<v.length;j++){if(!v[j])continue;if(!R[j]){let S=R.slice(),d=I[v[j]];S[j]=v.map(x=>m(x*d));return S;}let d=v[j];v=v.map((x,k)=>m(x-d*R[j][k]));}return R;}
function gc(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function exact(R,v){v=v.map(BigInt);for(let j=0;j<v.length;j++){if(!v[j])continue;if(!R[j]){let S=R.slice(),d=0n;for(let x of v)d=gc(d,x);S[j]=v.map(x=>x/d);return S;}let a=R[j][j],b=v[j],d=gc(a,b);v=v.map((x,k)=>(a/d)*x-(b/d)*R[j][k]);let q=0n;for(let x of v)q=gc(q,x);if(q>1n)v=v.map(x=>x/q);}return R;}
function rat(a,b=1n){let d=gc(a,b);if(b<0n)d=-d;return[a/d,b/d];}
const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]);
const key=a=>a.map(String).join("/");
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

function test(tn,td){
  const n=19,ts=[0,td,tn],P=perm(3);
  const E=(i,j,s)=>{let v=Array(n).fill(0);const x=k=>(k%7)-1,y=k=>k===0?-1:5+k;if(x(i)>=0)v[x(i)]+=s;if(x(j)>=0)v[x(j)]-=s;if(y(i)>=0)v[y(i)]+=td;if(y(j)>=0)v[y(j)]-=td;return v;};
  const group=B=>{let mask=0n,R=[];for(const C of B)for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){const x=Math.min(C[i],C[j]),y=Math.max(C[i],C[j]);if(x%7===y%7)return null;mask|=1n<<BigInt(x*14+y);if(j===0)R.push([C[i],C[0]]);}return{B,mask,R};};
  const tally=[0,0,0,0,0,0], guards=[];
  for(let i=0;i<7;i++)for(let j=0;j<i;j++){let v=Array(n).fill(0);v[i-1]=1;if(j)v[j-1]=-1;guards.push(v);}
  for(let i=0;i<7;i++)guards.push(E(i,i+7,0));
  for(const A of P)for(const B of P){
    const L=ts.map((_,i)=>{
      const fh=[4,5,6].filter(v=>v!==4+i),gh=[11,12,13].filter(v=>v!==11+B[i]);
      const fa=[1,2,3].filter(v=>v!==1+i),ga=[8,9,10].filter(v=>v!==8+A[i]); let out=[];
      for(let k=0;k<2;k++)for(let l=0;l<2;l++){
        const m=group([[7,1+i,4+i],[0,8+A[i],11+B[i]],[gh[l],...fa],[fh[k],...ga],[fh[1-k],gh[1-l]]]); if(m)out.push(m);
      }return out;
    });
    for(const a of L[0])for(const b of L[1]){
      if(a.mask&b.mask)continue;tally[0]++;
      for(const c of L[2]){
        if((a.mask|b.mask)&c.mask)continue;tally[1]++;
        const X=[a,b,c].flatMap((G,j)=>G.R.map(([x,y])=>E(x,y,ts[j])));
        let C=Array(n);for(const v of X) C=put(C,v);
        if(C.filter(Boolean).length===n){tally[2]++;continue;}
        let D=Array(n);for(const v of X) D=exact(D,v);
        if(D.filter(Boolean).length===n){tally[3]++;continue;}
        if(guards.some(v=>exact(D,v)===D)){tally[4]++;continue;}
        tally[5]++;
      }
    }
  }
  if(tally.join(",")!=="120,48,48,0,0,0")throw Error(JSON.stringify(tally));
  console.log(JSON.stringify({tn,td,tally}));
}
for(const [n,d] of [[5,1],[1,5],[-4,1],[-1,4],[4,5],[5,4]])test(n,d);
