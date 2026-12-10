"use strict";
const sg=[1,-1,1,-1,-1,1,-1,1,1,1,1,-1,-1,-1], hullRow=[0,1,2,3,0,1,2,3];
const supp=[[[0,1],[6,7]],[[1,2],[5,6]],[[2,3],[4,5]]];
const bits=Array.from({length:14},(_,i)=>Array.from({length:14},(_,j)=>1n<<BigInt(14*Math.min(i,j)+Math.max(i,j))));
const pm=B=>{let S=0n;for(let i=0;i<B.length;i++)for(let j=0;j<i;j++)S|=bits[B[i]][B[j]];return S;};
const spr=supp.map(p=>p.reduce((x,b)=>x|pm(b),0n)), fullspr=spr.reduce((a,b)=>a|b,0n);
function placements(){const out=[];for(let a=0;a<4;a++)for(let b=a;b<4;b++)for(let c=b;c<4;c++)out.push([a,b,c]);return out;}
function partitions(row,s){
 const sup=supp[s].flat(),ls=[...Array(14).keys()].filter(i=>!sup.includes(i));
 let parts=[];
 function go(r,p,mask,c3,c4){
  if(!r.length){if(p.length===4&&(c3===2||c4===1))parts.push({p,mask});return;}
  if(p.length===4||r.length<2*(4-p.length)||r.length>4*(4-p.length))return;
  const u=r[0];
  for(let k=2;k<=4;k++){
   if(k===3&&(c3>=2||c4)||k===4&&(c4||c3))continue;
   function sub(B,j,rs,mp,side){
    if(B.length===k){if(side===3)go(r.filter(x=>!B.includes(x)),[...p,B],mask|mp,c3+(k===3),c4+(k===4));return;}
    for(let a=j;a<r.length;a++){
     const v=r[a];if(rs&(1<<row[v]))continue;
     let w=0n;for(const x of B)w|=bits[v][x];if(w&(fullspr^spr[s]))continue;
     sub([...B,v],a+1,rs|1<<row[v],mp|w,side|(sg[v]>0?1:2));
    }
   }
   sub([u],1,1<<row[u],0n,sg[u]>0?1:2);
  }
 }
 go(ls,[],spr[s],0,0);return parts;
}

const p=1009, mo=x=>(x%p+p)%p,iv=Array(p).fill(0);iv[1]=1;for(let a=2;a<p;a++)iv[a]=mo(-Math.floor(p/a)*iv[p%a]);
function ins(R,raw,n){let a=raw.slice();
 for(let j=0;j<n;j++){let v=a[j];if(!v)continue;if(!R[j]){let out=R.slice(), k=iv[v];for(let i=j;i<n;i++)a[i]=mo(a[i]*k);out[j]=a;return out;}
 const r=R[j];a[j]=0;for(let i=j+1;i<n;i++)a[i]=mo(a[i]-v*r[i]);}return R;
}
const vec=(n,i,x=1)=>Array.from({length:n},(_,j)=>j===i?x:0);
const add=(a,b,k=1)=>a.map((x,i)=>x+k*b[i]), rank=R=>R.filter(Boolean).length;
function bases(row,n,d){
 const X=[vec(10,-1),vec(10,0),add(vec(10,0),vec(10,1)),add(add(vec(10,0),vec(10,1)),vec(10,2))];
 const H=vec(10,3,d),B=vec(10,1,d),A=vec(10,0,n),C=vec(10,2,n);
 const Y=[H,H,add(H,B,-1),add(add(H,B,-1),C,-1),vec(10,-1),add(vec(10,-1),A,-1),add(add(vec(10,-1),A,-1),B,-1),add(add(vec(10,-1),A,-1),B,-1),...Array.from({length:6},(_,i)=>vec(10,4+i,d))];
 const W=sg.map((s,i)=>vec(8,i<4?0:i<8?1:i-6,s));
 const w4=[];
 for(let r=0;r<4;r++)w4.push(W.reduce((p,v,i)=>row[i]===r?add(p,v):p,vec(8,-1)));
 const coords=[0,d,n].map(s=>Y.map((y,i)=>add(y,X[row[i]],s)));
 const list=supp.map((_,i)=>partitions(row,i).map(({p,mask})=>{
 const geo=[],weights=[];for(const B of p){for(let j=1;j<B.length;j++)geo.push(add(coords[i][B[j]],coords[i][B[0]],-1).map(mo));weights.push(B.reduce((p,v)=>add(p,W[v]),vec(8,-1)).map(mo));}
 return {p,mask,geo,weights};
 }));
 return {X,Y,W,w4,list};
}
function run(n,d){
 const placementsAll=placements();let T=[0,0,0,0,0,0,0,0,0], samples=[];
 for(const F of placementsAll)for(const G of placementsAll){
 const row=[...hullRow,...F,...G],s=bases(row,n,d),Ls=s.list;
 if(Ls.some(p=>!p.length))continue;
 const W0=s.w4.reduce((R,v)=>ins(R,v.map(mo),8),Array(8));
 for(const a of Ls[0]){
 const A=a.geo.reduce((R,v)=>ins(R,v,10),Array(10)),W1=a.weights.reduce((R,v)=>ins(R,v,8),W0);
 if(rank(W1)===8)continue;
 for(const b of Ls[1]){
 if(a.mask&b.mask)continue;T[0]++;
 const B=b.geo.reduce((R,v)=>ins(R,v,10),A);
 if(rank(B)===10){T[1]++;continue;}
 const W2=b.weights.reduce((R,v)=>ins(R,v,8),W1);
 if(rank(W2)===8){T[2]++;continue;}
 for(const c of Ls[2]){
 if((a.mask|b.mask)&c.mask)continue;T[3]++;
 const C=c.geo.reduce((R,v)=>ins(R,v,10),B);
 if(rank(C)===10){T[4]++;continue;}
 const W3=c.weights.reduce((R,v)=>ins(R,v,8),W2);
 if(rank(W3)===8){T[5]++;continue;}
 T[6]++;if(samples.length<10)samples.push({F,G,p:[a.p,b.p,c.p],geoRank:rank(C),wtRank:rank(W3)});
 }
 }
 }
 }
 const expected=d===1?[1428962,1408214,16590,75038,75038,0,0,0,0]:[1428962,1408406,16430,74886,74886,0,0,0,0];
 if(T.join(",")!==expected.join(","))throw Error(JSON.stringify({n,d,T,samples}));
 console.log(JSON.stringify({n,d,T,samples}));
}
run(5,1);run(5,4);
