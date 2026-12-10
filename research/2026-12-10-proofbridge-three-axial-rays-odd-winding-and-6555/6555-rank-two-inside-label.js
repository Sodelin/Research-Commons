"use strict";
const rg=n=>Array.from({length:n},(_,i)=>i);
const bit=rg(14).map(i=>rg(14).map(j=>1n<<BigInt(14*Math.min(i,j)+Math.max(i,j))));
const mask=B=>B.reduce((m,C)=>C.reduce((w,x,i)=>C.slice(0,i).reduce((v,y)=>v|bit[x][y],w),m),0n);
const lbs=C=>C.reduce((m,x)=>m|(1<<x),0),one=m=>!(m&(m-1));
const ts=[[5,1],[1,5],[-4,1],[-1,4],[4,5],[5,4]];
function assemble(N,F,G,D,first=false){
 // Apply typed role slots, then complete all residual equal opposite pairs.
 const n=N.length,Fslots=rg(n).map(()=>[]),Gslots=rg(n).map(()=>[]),k=D.B.length;
 for(let g=0;g<k;g++){const [f,gg]=D.B[g];for(const i of f)Fslots[i].push(g);for(const i of gg)Gslots[i].push(g);}
 if(rg(n).some(i=>F[i].length-Fslots[i].length!==G[i].length-Gslots[i].length||Fslots[i].length>F[i].length||Gslots[i].length>G[i].length))return [];
 const out=new Map();
 function f(i,A,MF){
  if(i===n){
   if(D.anchor>=0&&lbs(A[D.anchor])&Epair) { if(!one(lbs(A[D.anchor])&Epair))return; }
   const id=mask(A);if(out.has(id))return;out.set(id,{B:A.map(a=>a.slice()),mask:id,E:lbs(A[0]),U:D.anchor>=0&&D.which===0?lbs(A[D.anchor]):0,V:D.anchor>=0&&D.which===1?lbs(A[D.anchor]):0});
   return;
  }
  const FS=Fslots[i],GS=Gslots[i],fids=F[i],gids=G[i],block=A;
  function add(slots,ids,chosen,used,ret,idx=0){
   if(idx===slots.length){ret(chosen,used);return;}
   for(let j=0;j<ids.length;j++){
    if(used>>j&1)continue;
    if(idx>0&&slots[idx]===slots[idx-1]&&ids[j]<chosen[idx-1])continue;
    add(slots,ids,[...chosen,ids[j]],used|1<<j,ret,idx+1);
    if(first)break;
   }
  }
  add(FS,fids,[],0,(pf,uf)=>add(GS,gids,[],0,(pg,ug)=>{
   const B=block.map(a=>a.slice());
   pf.forEach((x,i)=>B[FS[i]].push(x));pg.forEach((x,i)=>B[GS[i]].push(x));
   const xf=fids.filter((_,j)=>!(uf>>j&1)),xg=gids.filter((_,j)=>!(ug>>j&1));
   function eq(j,rem,C){
    if(j===xf.length){f(i+1,C);return;}
    for(let l=0;l<rem.length;l++){eq(j+1,rem.filter((_,r)=>r!==l),[...C,[xf[j],rem[l]]]);if(first)break;}
   }
   eq(0,xg,B);
  }));
 }
 f(0,Array.from({length:k},()=>[]),0);
 return [...out.values()];
}
let Epair=0;


function solve(id,N,S){
 let i=0,j=7;
 const F=N.map(k=>rg(k).map(()=>i++)),G=N.map(k=>rg(k).map(()=>j++));Epair=0;
 const V=S.map((q,i)=>assemble(N,F,G,{B:q,anchor:-1},i===0)),ans=Array(3).fill(0);
 for(const a of V[0])for(const b of V[1]){if(a.mask&b.mask)continue;ans[0]++;
 for(const c of V[2]){if((a.mask|b.mask)&c.mask)continue;ans[1]++;
 for(const d of V[3]){if((a.mask|b.mask|c.mask)&d.mask)continue;ans[2]++;

 }}}
 const expected=[[8,0,0],[44,28,0],[45,72,0]][id];
 if(ans.join()!==expected.join())throw Error(JSON.stringify({id,ans}));
 console.log(JSON.stringify({id,size:V.map(w=>w.length),ans}));
}
const P=[[0,0],[1]],p=[[1],[0,0]],Q=[[0,1],[2]],q=[[2],[0,1]];
const M=[P,p,Q,q],S=[Q,Q,q,q],L=[p,Q,[[0,2],[1,1]]],R=[P,q,[[1,1],[0,2]]],B=[[[0,2],[1,1]],[[1,1],[0,2]]];
solve(0,[3,2,2],[[P,p],M,M,S]);
solve(1,[2,3,2],[[Q,q],L,R,B]);
solve(2,[3,2,2],[[Q,q],M,M,M]);
