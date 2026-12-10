"use strict";
// Same notation p=T(z,a) root h, q=T(z,b) root H. Rank-free.
const rg=n=>Array.from({length:n},(_,i)=>i);
function comps(n,k){if(!k)return n===0?[[]]:[];return rg(n+1).flatMap(i=>comps(n-i,k-1).map(a=>[i,...a]));}
const cases=[
 [0,1,2,3,4], // all distinct (apart from sum constraints)
 [0,0,1,2,3], // z=a only
 [0,1,0,2,3], // z=b
 [0,1,2,2,3], // b=h only
 [0,0,1,1,2], // z=a and b=h
];
function run([z,a,b,h,H]){
 const n=1+Math.max(z,a,b,h,H);
 const P=[[z,a],[h]],p=[[h],[z,a]], Q=[[z,b],[H]],q=[[H],[z,b]];
 const E=[[a,H],[b,h]],R=[[z,z,a],[H]],r=[[H],[z,z,a]];
 // Each entry is [name, groups, index of anchored group, anchor].
 const C=[["P4",[P,P,p,q],3,"V"],["Q4",[Q,q,q,P],3,"U"],
          ["PB",[P,p,E],2,"V"],["QB",[Q,q,E],2,"U"]];
 if(b===h)C.push(["PT",[P,P,r],2,"V"],["QT",[q,q,R],2,"U"]);
 if(b===z)C.push(["PA",[p,[[a,a,H],[h,h]]],1,"V"]);
 if(a===z)C.push(["QA",[Q,[[H,H],[b,b,h]]],1,"U"]);
 const accept=[];
 for(const m of comps(5,n)){
  const F=m.slice(),G=m.slice();F[a]++;F[H]++;G[b]++;G[h]++;
  const N=[...F,...G];
  for(let i=0;i<C.length;i++)for(let j=i;j<C.length;j++){
   const views=[[E],[P,q],C[i][1],C[j][1]],D=rg(2*n).map(()=>rg(2*n).map(()=>0));
   let ok=true;
   for(const V of views){
    const f=F.slice(),g=G.slice();
    for(const [X,Y] of V){
     for(const x of X)f[x]--;for(const y of Y)g[y]--;
     const t=[...X,...Y.map(x=>x+n)].sort((a,b)=>a-b);
     for(let r=0;r<t.length;r++)for(let s=0;s<r;s++)D[t[s]][t[r]]++;
    }
    for(let x=0;x<n;x++){if(f[x]<0||f[x]!==g[x])ok=false;D[x][x+n]+=f[x];}
   }
   for(let x=0;x<2*n;x++)for(let y=x;y<2*n;y++)
    if(D[x][y]>(x===y?N[x]*(N[x]-1)/2:N[x]*N[y]))ok=false;
   if(!ok)continue;
   const A=[C[i],C[j]];
   if(A.some(c=>c[3]!=="U"))throw Error(JSON.stringify({m,A}));
   const blocks=[E,P,...A.map(c=>c[1][c[2]])],X=blocks.flatMap(r=>r[0]),Y=blocks.flatMap(r=>r[1]);
   const nx=X.filter(x=>x===a).length,ny=Y.filter(y=>y===h).length;
   // F tier a either requires more repeats than the three available,
   // or forces U F and then its opposite tier h cannot repeat at all.
   if(!(nx>F[a]&&(nx-3>F[a]||ny>G[h])))throw Error(JSON.stringify({m,A,nx,ny,F,G}));
   accept.push([m,A.map(c=>c[0]),nx,ny]);
  }
 }
 return accept;
}
const rows=cases.map(run),expected=[0,0,0,0,6];
if(rows.some((a,i)=>a.length!==expected[i]))throw Error(JSON.stringify(rows));
console.log(JSON.stringify(rows));
