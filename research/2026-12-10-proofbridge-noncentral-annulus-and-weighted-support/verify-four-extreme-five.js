"use strict";
// Exact support-level counts for a 14-point 4x5 tight cofactor grid.
const z=0n, t=1n;
const vec=(a,b,c)=>[a,b,c], add=(a,b,k=1n)=>a.map((x,i)=>x+k*b[i]),sub=(a,b)=>add(a,b,-1n);
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const key=v=>v.join(",");
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;}
function prim(a){let d=a.reduce(gcd,0n);if(!d)return a;if(a.find(x=>x)<0n)d=-d;return a.map(x=>x/d);}
function run(num,den){
 const n=BigInt(num),d=BigInt(den), X=[vec(z,z,z),vec(t,z,z),vec(t,t,z),vec(t,t,t)],
 Y=[vec(-n,-d,z),vec(-n,z,z),vec(z,z,z),vec(z,z,n),vec(z,d,n)],
 rows=[[2,3,4],[1,2,3,4],[0,1,2,3],[0,1,2]], coords=rows.flatMap((r,i)=>r.map(j=>[X[i],Y[j]]));
 const V=[d,n].map(k=>coords.map(([x,y])=>add(y,x,k)));
 const eq=new Map();
 for(const vals of V)for(let j=0;j<vals.length;j++)for(let i=0;i<j;i++){const v=prim(sub(vals[i],vals[j]));if(v.some(c=>c>0n)&&v.some(c=>c<0n))eq.set(key(v),v);}
 const L=[...eq.values()], pts=new Map();for(let i=0;i<L.length;i++)for(let j=0;j<i;j++){
   const v=prim(cross(L[i],L[j]));if(v.every(x=>x>0n))pts.set(key(v),v);
 }
 const map={generic:{},line:{},point:{}}, hit=[];
 function mark(cat,c,guard){const s=c.join(',');map[cat][s]=(map[cat][s]||0)+1;if(s==="5,7"||s==="7,5")hit.push([cat,s,guard.map(String)]);}
 mark("generic",V.map(v=>new Set(v.map(key)).size),[]);
 for(const line of L){const c=V.map(v=>v.filter((u,i)=>!v.slice(0,i).some(w=>cross(sub(u,w),line).every(x=>!x))).length);mark("line",c,line);}
 for(const h of pts.values()){const c=V.map(v=>new Set(v.map(w=>String(dot(w,h)))).size);mark("point",c,h);}
 const expected=den===1?[34,182]:[31,165];
 if([L.length,pts.size].join()!==expected.join()||hit.length)throw Error("unexpected arrangement");
 const pairs=Object.values(map).flatMap(obj=>Object.keys(obj).map(x=>x.split(",").map(Number)));
 if(pairs.some(([a,b])=>a===5||b===5))throw Error("unexpected five-level projection");
 if(pairs.some(([a,b])=>a<=7&&b<=7))throw Error("unexpected sparse residual pair");
 console.log(JSON.stringify({num,den,lines:L.length,points:pts.size,map,hit}));
}
run(5,1);run(5,4);
