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
function combinations(n,k){
 const out=[];function f(p=[],s=0){if(p.length===k){out.push(p);return;}for(let j=s;j<n;j++)f([...p,j],j+1);}f();return out;
}

function heavyPatterns(){
 const p=[],out=[], all=510;
 for(let a=1;a<9;a++)for(let b=a+1;b<9;b++)if(Math.floor(a/3)!==Math.floor(b/3)&&a%3!==b%3)p.push({ A:[a,b],mask:(1<<a)|(1<<b) });
 const code=(q,fx,gx)=>q.map(o=>o.A.map(x=>3*fx[Math.floor(x/3)]+gx[x%3]).sort().join("")).sort().join("/");
 const seen=new Set();
 function walk(i,Q=[],u=0){
 if(Q.length===4){if(u!==all)return;let k=null;for(const f of [[0,1,2],[0,2,1]])for(const g of [[0,1,2],[0,2,1]]){const l=code(Q,f,g);if(k===null||l<k)k=l;}if(!seen.has(k)){seen.add(k);out.push(Q);}return;}
 for(let j=i;j<p.length;j++)if(!(u&p[j].mask))walk(j+1,[...Q,p[j]],u|p[j].mask);
 }
 walk(0);return out;
}
function light(){
 let r=[],Cs=combinations(4,2),Ps=perm(2);
 for(const f of Cs)for(const g of Cs){const F=[0,1,2,3].filter(x=>!f.includes(x)),G=[0,1,2,3].filter(x=>!g.includes(x));for(const p of Ps)r.push({f,g,P:F.map((x,i)=>[x,G[p[i]]])});}
 return r;
}
const H=heavyPatterns(),L=light(),lightFirst=[{f:[0,1],g:[0,1],P:[[2,2],[3,3]]}];
function run(tn,td){
 const slopes=[[td,0],[0,td],[td,td],[td,tn]],v=26,T=[0,0,0,0,0,0],ranks={};
 const E=(i,j,k)=>{let r=Array(v).fill(0),[a,b]=slopes[k];if(i){let s=2*i-2;r[s]+=a;r[s+1]+=b;}if(j){let s=2*j-2;r[s]-=a;r[s+1]-=b;}return r;};
 function view({f,g,P},k,hh){
 const e=hh.A.map(x=>[Math.floor(x/3),7+x%3]), fh=[0,1,2].find(j=>!e.some(x=>x[0]===j)), gh=[7,8,9].find(j=>!e.some(x=>x[1]===j));
 const B=[...e,[gh,...f.map(j=>3+j)],[fh,...g.map(j=>10+j)],...P.map(([i,j])=>[3+i,10+j])];
 let mask=0n,R=[];for(const C of B)for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){const x=Math.min(C[i],C[j]),y=Math.max(C[i],C[j]);mask|=1n<<BigInt(x*14+y);if(j===0)R.push(E(C[i],C[0],k));}
 return {mask,R};
 }
 for(const Hpat of H){const Q=[lightFirst,L,L,L].map((p,k)=>p.map(x=>view(x,k,Hpat[k])));
 const a=Q[0][0],ra=a.R.reduce(put,Array(v));
 for(const b of Q[1]){if(a.mask&b.mask)continue;T[0]++;const rb=b.R.reduce(put,ra);
 for(const c of Q[2]){if((a.mask|b.mask)&c.mask)continue;T[1]++;const rc=c.R.reduce(put,rb);
 for(const d of Q[3]){if((a.mask|b.mask|c.mask)&d.mask)continue;T[2]++;const rd=d.R.reduce(put,rc);if(rd.filter(Boolean).length===v){T[3]++;continue;}
 T[4]++;const r=[...a.R,...b.R,...c.R,...d.R].reduce(exact,Array(v));let rk=r.filter(Boolean).length;ranks[rk]=(ranks[rk]||0)+1;if(rk===v){T[5]++;continue;}
 }}}
 }
 if(H.length!==3||T.join(",")!=="94,1352,1224,1224,0,0")throw Error(JSON.stringify(T));console.log(JSON.stringify({tn,td,heavyPatterns:H.length,T,ranks}));
}
for(const [n,d] of [[5,1],[1,5],[-4,1],[-1,4],[4,5],[5,4]])run(n,d);
