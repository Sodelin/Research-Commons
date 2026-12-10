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
 const L0=product(P0).map(split).filter(Boolean),L1=product(P1).map(split).filter(Boolean);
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
 product(P2).forEach(splits4);
 const need=[];
 for(let i=0;i<7;i++)for(let j=0;j<i;j++){let v=Array(n).fill(0);v[i-1]=1;if(j)v[j-1]=-1;need.push(v);}
 for(let i=0;i<7;i++)need.push(E(i,i+7,0));
 const T=[0,0,0,0,0,0,0,0,0,0,0], saved=[];
 function read(R) {
 const rk=R.filter(Boolean).length;
 if(need.some(v=>exact(R,v)===R)){T[6]++;return;}
 if(rk!==18){T[7]++;if(saved.length<2)saved.push({rk});return;}
 const z=Array(n), j=[...Array(n).keys()].find(i=>!R[i]);z[j]=rat(1n);
 for(let i=n-1;i>=0;i--)if(R[i]){let a=rat(0n);for(let j=i+1;j<n;j++)a=sub(a,mul(rat(R[i][j]),z[j]));z[i]=div(a,rat(R[i][i]));}
 const X=i=>i%7?z[i%7-1]:rat(0n),Y=i=>i?z[6+i-1]:rat(0n);
 const F=Array.from({length:7},(_,i)=>[X(i),Y(i)]),G=Array.from({length:7},(_,i)=>[X(7+i),Y(7+i)]);
 const card=[];
 for(const s of ts){let d=rat(BigInt(s),BigInt(td)), M=new Set();for(let i=0;i<14;i++)M.add(key(add(Y(i),mul(X(i),d))));card.push(M.size);}
 if(card.join(",")!=="6,6,5"){T[8]++;return;}
 const area=(a,b,c)=>sub(mul(sub(b[0],a[0]),sub(c[1],a[1])),mul(sub(b[1],a[1]),sub(c[0],a[0])))[0];
 function inHull(Q,c){for(let i=0;i<Q.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){const a=Q[i],b=Q[j],d=Q[k],s=area(a,b,d);if(s&&[area(a,b,c),area(b,d,c),area(d,a,c)].every(o=>!o||(o>0n)===(s>0n)))return true;}return false;}
 const fi=G.findIndex(x=>inHull(F,x)),gi=F.findIndex(x=>inHull(G,x));
 if(fi>=0&&gi>=0){T[9]++;return;}
 T[10]++;if(saved.length<2)saved.push({card,fi,gi,F:F.map(a=>a.map(key)),G:G.map(a=>a.map(key))});
 }
 for(const a of L0){
 let ra=Array(n), A=a.rows.map(([i,j])=>E(i,j,ts[0]));for(const v of A)ra=put(ra,v);
 for(const b of L1){if(a.mask&b.mask)continue;T[0]++;
 let rb=ra,B=b.rows.map(([i,j])=>E(i,j,ts[1]));for(const v of B)rb=put(rb,v);
 if(rb.filter(Boolean).length===n){T[1]++;continue;}
 for(const c of L2){if((a.mask|b.mask)&c.mask)continue;T[2]++;
 let rc=rb,C=c.rows.map(([i,j])=>E(i,j,ts[2]));for(const v of C)rc=put(rc,v);
 if(rc.filter(Boolean).length===n){T[3]++;continue;}
 const M=[...A,...B,...C];
 let R=Array(n);for(const v of M)R=exact(R,v);
 if(R.filter(Boolean).length===n){T[4]++;continue;}
 T[5]++;read(R);
 }
 }
 }
 const target=N.length===3?"8,0,0,0,0,0,0,0,0,0,0":N[0]===3?"454,0,0,0,0,0,0,0,0,0,0":"679,0,756,756,0,0,0,0,0,0,0";
 if(T.join(",")!==target)throw Error(JSON.stringify({N,tn,td,T}));
 console.log(JSON.stringify({N,tn,td,lc:[L0.length,L1.length,L2.length],T,saved}));
}
for(const [n,d] of [[5,1],[1,5],[-4,1],[-1,4],[4,5],[5,4]])for(const N of [[3,2,2],[2,3,2],[3,4],[2,5]])run(N,n,d);
