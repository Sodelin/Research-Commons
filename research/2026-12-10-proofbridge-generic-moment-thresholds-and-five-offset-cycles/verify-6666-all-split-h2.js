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
const he=[[10,12],[10,13],[11,12],[11,13]], p0=all(5,3).filter(x=>x.P.every(([a,b])=>a===b));
function light(){const out=[];let Ps=perm(3),Cs=combinations(5,2);
 for(const f of Cs)for(const g of Cs){const ff=[0,1,2,3,4].filter(x=>!f.includes(x)),gg=[0,1,2,3,4].filter(x=>!g.includes(x));for(const q of Ps)out.push({f,g,P:ff.map((x,i)=>[x,gg[q[i]]])});}
 return out;
}
function run(tn,td){
 const slopes=[[td,0],[0,td],[td,td],[td,tn]], pool=light(), first=[{f:[0,1],g:[0,1],P:[[2,2],[3,3],[4,4]]}],v=26;
 const E=(i,j,k)=>{let r=Array(v).fill(0),[a,b]=slopes[k];const J=x=>x<10?2*x:x===10?-1:2*x-2;let s=J(i),t=J(j);if(s>=0){r[s]+=a;r[s+1]+=b;}if(t>=0){r[t]-=a;r[t+1]-=b;}return r;};
 const view=({f,g,P},k)=>{let [fh,gh]=he[k],B=[he[k],[25-gh,...f],[21-fh,...g.map(i=>i+5)],...P.map(([a,b])=>[a,b+5])],mask=0n,R=[];
 for(const C of B)for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){const x=Math.min(C[i],C[j]),y=Math.max(C[i],C[j]);mask|=1n<<BigInt(x*14+y);if(j===0)R.push(E(C[i],C[0],k));}return{B,mask,R};};
 const choices=[first,...Array(3).fill(pool)].map((L,k)=>L.map(p=>view(p,k)));
 let T=[0,0,0,0,0,0,0], ranks={};
 const a=choices[0][0],ra=a.R.reduce(put,Array(v));
 for(const b of choices[1]){if(a.mask&b.mask)continue;T[0]++;let rb=b.R.reduce(put,ra);
 for(const c of choices[2]){if((a.mask|b.mask)&c.mask)continue;T[1]++;let rc=c.R.reduce(put,rb);if(rc.filter(Boolean).length===v){T[2]++;continue;}
 for(const d of choices[3]){if((a.mask|b.mask|c.mask)&d.mask)continue;T[3]++;let rd=d.R.reduce(put,rc);if(rd.filter(Boolean).length===v){T[4]++;continue;}
  T[5]++;const R=[...a.R,...b.R,...c.R,...d.R].reduce(exact,Array(v));const rank=R.filter(Boolean).length;ranks[rank]=(ranks[rank]||0)+1;
 }}}
 if(T.join(",")!=="132,9204,0,130800,130800,0,0")throw Error(JSON.stringify(T));console.log(JSON.stringify({tn,td,T,ranks}));
}
for(const [n,d] of [[5,1],[1,5],[-4,1]])run(n,d);
