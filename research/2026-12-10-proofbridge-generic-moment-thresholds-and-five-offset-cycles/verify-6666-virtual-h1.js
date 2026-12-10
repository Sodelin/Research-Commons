"use strict";
const MENUS=[[5,1],[1,5],[-4,1],[-1,4],[4,5],[5,4]];
const mod=1009, mo=x=>(x%mod+mod)%mod;
const inv=Array(mod).fill(0);inv[1]=1;for(let i=2;i<mod;i++)inv[i]=mo(-Math.floor(mod/i)*inv[mod%i]);
function insert(R,v){v=v.map(mo);for(let j=0;j<v.length;j++){if(!v[j])continue;const row=R[j];if(!row){let S=R.slice(),q=inv[v[j]];S[j]=v.map(x=>mo(x*q));return S;}const c=v[j];v=v.map((x,k)=>mo(x-c*row[k]));}return R;}
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function ins(R,raw){let v=raw.map(BigInt);for(let j=0;j<v.length;j++){if(!v[j])continue;const row=R[j];if(!row){let S=R.slice(),g=0n;for(const x of v)g=gcd(g,x);S[j]=v.map(x=>x/g);return S;}const g=gcd(v[j],row[j]),c=v[j]/g,d=row[j]/g;v=v.map((x,k)=>d*x-c*row[k]);let h=0n;for(const x of v)h=gcd(h,x);if(h>1n)v=v.map(x=>x/h);}return R;}
function bins(n,m){const out=[];function f(p=[],r=Array(3).fill(m)){if(p.length===n){out.push(p);return;}for(let j=0;j<3;j++)if(r[j]){let x=r.slice();x[j]--;f([...p,j],x);}}f();return out;}
function matchs(n,f,g,k){const Fs=[],Gs=[],out=[];for(let i=0;i<n;i++){if(f[i]!==k)Fs.push(i);if(g[i]!==k)Gs.push(i);}
 function walk(p=[],r=Gs){let i=Fs[p.length];if(i===undefined){out.push(p);return;}for(let z=0;z<r.length;z++)if(r[z]!==i)walk([...p,[i,r[z]]],r.filter((_,j)=>j!==z));}
 walk();return out;}

function rat(a,b=1n){let g=gcd(a,b);if(b<0n)g=-g;return[a/g,b/g];}
const Radd=(a,b)=>rat(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),Rneg=a=>[-a[0],a[1]],Rsub=(a,b)=>Radd(a,Rneg(b)),Rmul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),Rdiv=(a,b)=>rat(a[0]*b[1],a[1]*b[0]);
function classify(R,ss,f,g,den){
 let n=f.length, x=Array(n+1);x[n]=rat(1n);
 if(R.filter(Boolean).length!==n)throw Error("non-line");
 for(let i=n-1;i>=0;i--){let z=rat(0n);for(let j=i+1;j<=n;j++)z=Rsub(z,Rmul(rat(R[i][j]),x[j]));x[i]=Rdiv(z,rat(R[i][i]));}
 const sl=ss.map(x=>rat(BigInt(x),BigInt(den)));
 let F=[[rat(0n),rat(0n)]],G=[[rat(0n),rat(1n)]];
 for(let i=0;i<n;i++){F.push([x[i],Rsub(rat(1n),Rmul(sl[f[i]],x[i]))]);G.push([x[i],Rneg(Rmul(sl[g[i]],x[i]))]);}
 const key=a=>a.map(String).join("/");
 const xy=(a,b,c)=>Rsub(Rmul(Rsub(b[0],a[0]),Rsub(c[1],a[1])),Rmul(Rsub(b[1],a[1]),Rsub(c[0],a[0])))[0];
 function contains(H,w){
   for(let i=0;i<H.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
      const a=H[i],b=H[j],c=H[k],o=xy(a,b,c);
      if(o && [xy(a,b,w),xy(b,c,w),xy(c,a,w)].every(q=>q===0n||(q>0n)===(o>0n)))return true;
   }
   return false;
 }
 const counts=[];
 for(const s of sl){const m=new Map();for(const [H,sg]of[[F,1],[G,-1]])for(let i=0;i<H.length;i++){const [a,b]=H[i],k=key(Radd(b,Rmul(s,a)));let val=m.get(k)||0;val+=sg*(i===0?2:1);m.set(k,val);}if([...m.values()].some(Boolean))throw Error("not switch");counts.push(m.size);}
 return {counts,incF:G.map(w=>contains(F,w)),incG:F.map(w=>contains(G,w)),F:F.map(P=>P.map(key)),G:G.map(P=>P.map(key))};
}
function test(n,num,den){const m=n/3, f=Array.from({length:n},(_,i)=>Math.floor(i/m)), ss=[0,den,num], B=bins(n,m);
 const eye=(i,j=-1)=>Array.from({length:n+1},(_,k)=>(k===i?1:0)-(k===j?1:0));
 const guards=[];for(let i=0;i<=n;i++)guards.push(eye(i));for(let i=0;i<n;i++)for(let j=0;j<i;j++)guards.push(eye(i,j));
 let tally=[0,0,0,0,0,0,0], residual=[0,0,0], examples=[];
 for(const g of B){
 const marks=Array.from({length:3},(_,k)=>matchs(n,f,g,k).map(P=>{
   let mask=0n;
   const E=P.map(([i,j])=>{mask|=1n<<BigInt(i*n+j);let v=Array(n+1).fill(0);v[i]=ss[k]-ss[f[i]];v[j]+=ss[g[j]]-ss[k];v[n]=den;return v;});return {mask,E};
 }));
 for(const A of marks[0]){
  let ra=Array(n+1);for(const v of A.E)ra=insert(ra,v);
  for(const B of marks[1]){
  if(A.mask&B.mask)continue;tally[0]++;
  let rb=ra;for(const v of B.E)rb=insert(rb,v);
  if(rb.filter(Boolean).length===n+1){tally[1]++;continue;}
  for(const C of marks[2]){
  if((A.mask|B.mask)&C.mask)continue;tally[2]++;
  let rc=rb;for(const v of C.E)rc=insert(rc,v);
  if(rc.filter(Boolean).length===n+1){tally[3]++;continue;}
  tally[4]++;
  let exact=Array(n+1);for(const v of [...A.E,...B.E,...C.E])exact=ins(exact,v);
  
  for(let i=0;i<n+1;i++)for(let j=0;j<i;j++){
    // row coordinate for the heavy pair is zero (index n).
    let row=Array(n+1).fill(0);if(i<n)row[i]++;if(j<n)row[j]--;
    const S=ins(exact,row);
    if(ins(S,eye(n))===S){tally[5]++;continue;}
    if(S.filter(Boolean).length!==n){tally[6]++;examples.push({rank:S.filter(Boolean).length});continue;}
    const ex=classify(S,ss,f,g,den), xv=ex.F.map(x=>x[0]);
    if(new Set(xv).size!==n){residual[0]++;continue;}if(new Set([...ex.F,...ex.G].map(x=>x.join(","))).size!==2*(n+1)){residual[1]++;continue;}if(ex.counts.join(",")!=="6,6,6"){residual[2]++;continue;}examples.push(ex);
  }
  }
 }
 }
 }
 if(tally.join(",")!=="9492,7288,14112,13732,380,7260,0"||examples.length)throw Error("unexpected virtual H1");console.log(JSON.stringify({n,num,den,tally,residual,survive:examples.length}));
}
for(const [n,d] of MENUS)test(6,n,d);
