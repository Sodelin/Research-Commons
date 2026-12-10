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
function run(nH,tn,td){
 const nL=7-nH, ts=[0,td,tn],
 Hp=all(nH,nH-1),Lp=all(nL,nL-2), H0=first(nH,nH-1,Hp),L0=first(nL,nL-2,Lp);
 const T=[0,0,0,0,0,0,0,0,0,0,0], saved=[];
 const E=(i,j,s)=>{let v=Array(19).fill(0);const x=k=>(k%7)-1,y=k=>k===0?-1:5+k;if(x(i)>=0)v[x(i)]+=s;if(x(j)>=0)v[x(j)]-=s;if(y(i)>=0)v[y(i)]+=td;if(y(j)>=0)v[y(j)]-=td;return v;};
 // variables x_1,...,x_6, y_F1,...,y_F6,y_G0,...,y_G6; x_0=y_F0=0.
 function item(h,l,k){
 const reverse=[h.g[0]+7,...l.f.map(i=>i+nH)],ordinary=[h.f[0],...l.g.map(i=>i+nH+7)];
 const blocks=[reverse,ordinary,...h.P.map(([i,j])=>[i,j+7]),...l.P.map(([i,j])=>[i+nH,j+nH+7])];
 let mask=0n;const rows=[];for(const B of blocks)for(let i=0;i<B.length;i++)for(let j=0;j<i;j++){const x=Math.min(B[i],B[j]),y=Math.max(B[i],B[j]);if(x%7===y%7)return null;mask|=1n<<BigInt(x*14+y);if(j===0)rows.push(E(B[i],B[0],ts[k]));}
 return {reverse,ordinary,rows,mask};
 }
 const lists=[];
 for(let k=0;k<3;k++){
  const row=[];for(const h of k?Hp:H0)for(const l of k?Lp:L0){if(nL===3 && (l.P[0][0]!==k))continue;const o=item(h,l,k);if(o)row.push(o);}lists.push(row);
 }
 const need=[];
 for(let i=0;i<7;i++)for(let j=0;j<i;j++){let v=Array(19).fill(0);if(i)v[i-1]=1;if(j)v[j-1]=-1;need.push(v);}
 for(let i=0;i<7;i++)need.push(E(i,i+7,0));
 function read(R){
 const rk=R.filter(Boolean).length;
 if(need.slice(21).some(v=>exact(R,v)===R)){T[6]++;return;}
 if(rk!==18){T[7]++;return;}
 const z=Array(19), miss=[...Array(19).keys()].find(i=>!R[i]);z[miss]=rat(1n);
 for(let i=18;i>=0;i--)if(R[i]){let a=rat(0n);for(let j=i+1;j<19;j++)a=sub(a,mul(rat(R[i][j]),z[j]));z[i]=div(a,rat(R[i][i]));}
 const X=i=>i%7?z[i%7-1]:rat(0n),Y=i=>i?z[6+i-1]:rat(0n);
 const pos=[...Array(7).keys()].map(i=>[X(i),Y(i)]),neg=[...Array(7).keys()].map(i=>[X(7+i),Y(7+i)]);
 const card=[];
 for(const s of ts){let d=rat(BigInt(s),BigInt(td)), M=new Map();for(let i=0;i<14;i++){const k=key(add(Y(i),mul(X(i),d))),w=(i%7<nH?2:1)*(i<7?1:-1);M.set(k,(M.get(k)||0)+w);}if([...M.values()].some(Boolean))throw Error("not balanced");card.push(M.size);}
 if(card.some(x=>x!==6)||new Set(pos.map(a=>key(a[0]))).size!==6||new Set([...pos,...neg].map(a=>a.map(key).join(","))).size!==14){T[8]++;return;}
 const area=(a,b,c)=>sub(mul(sub(b[0],a[0]),sub(c[1],a[1])),mul(sub(b[1],a[1]),sub(c[0],a[0])))[0];
 function inHull(Q,c){for(let i=0;i<Q.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){const a=Q[i],b=Q[j],d=Q[k],s=area(a,b,d);if(s&&[area(a,b,c),area(b,d,c),area(d,a,c)].every(o=>!o||(o>0n)===(s>0n)))return true;}return false;}
 const fi=neg.findIndex(x=>inHull(pos,x)),gi=pos.findIndex(x=>inHull(neg,x));
 if(fi>=0&&gi>=0){T[9]++;return;}
 T[10]++;if(saved.length<4)saved.push({card,fi,gi,F:pos.map(a=>a.map(key)),G:neg.map(a=>a.map(key))});
 }
 for(const a of lists[0]){
 let R=Array(19);for(const v of a.rows)R=put(R,v);
 for(const b of lists[1]){
  if(a.mask&b.mask)continue;T[0]++;
  let Q=R;for(const v of b.rows)Q=put(Q,v);
  for(const c of lists[2]){
   if((a.mask|b.mask)&c.mask)continue;T[1]++;
   let S=Q;for(const v of c.rows)S=put(S,v);
   if(S.filter(Boolean).length===19){T[2]++;continue;}
   T[3]++;
   let Z=Array(19);for(const v of [...a.rows,...b.rows,...c.rows])Z=exact(Z,v);
   if(Z.filter(Boolean).length===19){T[4]++;continue;}
   T[5]++;for(const v of need.slice(0,21)) read(exact(Z,v));
  }
 }
 }
 const target=nH===3?"454,4872,4632,240,0,240,240,0,0,0,0":"1656,2688,2688,0,0,0,0,0,0,0,0";
 
 const expect=nH===3?"454,4872,4632,240,0,240,5040,0,0,0,0":"1656,2688,2688,0,0,0,0,0,0,0,0";if(T.join(",")!==expect)throw Error("unexpected virtual H34");console.log(JSON.stringify({nH,tn,td,lc:lists.map(x=>x.length),T,saved}));
}
for(const [n,d] of [[5,1],[1,5],[-4,1],[-1,4],[4,5],[5,4]]){run(3,n,d);run(4,n,d);}