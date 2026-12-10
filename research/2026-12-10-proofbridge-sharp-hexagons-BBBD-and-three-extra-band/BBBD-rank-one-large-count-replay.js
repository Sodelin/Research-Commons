#!/usr/bin/env node
"use strict";
// Complete count-only rank-one screen after ordinary heavy occurs on its own trade side.
function* rgs(n,a=[0],m=0) {if(a.length===n){yield a;return;}for(let j=0;j<=m+1;j++)yield* rgs(n,[...a,j],Math.max(j,m));}
const inc=(obj,i,n=1)=>obj[i]=(obj[i]||0)+n;
function cnt(A){const o={}; for(const i of A)inc(o,i);return o;}
const ks=o=>Object.keys(o).map(Number);
const pairkey=(a,b)=>Math.min(a,b)*20+Math.max(a,b);
function pairC(A){const o={};for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)inc(o,pairkey(A[i],A[j]));return o;}
function sumvec(n,plus,minus){const R=Array(n).fill(0);for(const i of plus)R[i]++;for(const i of minus)R[i]--;return R;}
const sub=(a,b)=>a.map((v,j)=>v-b[j]);
const add=(a,b)=>a.map((v,j)=>v+b[j]);
function size(v){return [v.reduce((a,b)=>a+Math.max(b,0),0),v.reduce((a,b)=>a+Math.max(-b,0),0)];}
function anchor(sets,F,G){
 let needed=-1;
 for(const [s,A] of sets){
  const set=cnt(A);
  for(const w of ks(set)){
   const d=3*set[w]-(s===0?F[w]||0:G[w]||0);
   if(d>0){
    if(d>2||needed>=0)return -2;
    needed=s*10+w;
   }
  }
 }
 return needed;
}
function rem(A,B){const t={...A};for(const i of B){t[i]--;if(t[i]<0||t[i]===undefined)return null;}return t;}
function takecap(C,L){const d=pairC(L),R={...C};for(const j of ks(d)){if(d[j]>(R[j]||0))return null;R[j]-=d[j];}return R;}
function* select(A,n,j=0){if(!n){yield [];return;}for(const i of ks(A))if(i>=j&&A[i]>0){const R={...A,[i]:A[i]-1};for(const L of select(R,n-1,i))yield [i,...L];}}
function* selectsplit(F,G,posHeavy){const X=posHeavy?F:G,Y=posHeavy?G:F;for(const h of select(X,1))for(const l of select(Y,2))if(!l.includes(h[0]))yield [h[0],l];}
const stats={part:0,norm:0,anchor:0,pair:0,lastD:0};
for(const seq of rgs(9)){
 stats.part++;
 const [h,x,a,b,e,f,...sing]=seq;
 if(h===a||h===b||h===e||h===f||x===e||x===f)continue;
 const n=Math.max(...seq)+1,F=cnt([h,h,x,...sing]),G=cnt([a,b,e,f,...sing]),δ=sumvec(n,[h,h,x],[a,b,e,f]);
 if(size(δ)[0]<2)continue;
 stats.norm++;
 const P=anchor([[0,[h]],[1,[a,b]]],F,G),U=anchor([[0,[h,x]],[1,[e,f]]],F,G);
 if(P===-2||U===-2||(P>=0&&P===U&&((P<10?F[P]:G[P-10])<2)))continue;
 stats.anchor++;
 const used={},caps={};
 for(const [K,v] of Object.entries(pairC([h,a+10,b+10])))inc(used,K,v*3);
 for(const [K,v] of Object.entries(pairC([h,x,e+10,f+10])))inc(used,K,v*3);
 for(const w of sing)inc(used,pairkey(w,w+10),3);
 for(let i=0;i<20;i++)for(let j=i;j<20;j++){
  const v=i<10?F[i]||0:G[i-10]||0,w=j<10?F[j]||0:G[j-10]||0;
  caps[pairkey(i,j)]=(i===j?v*(v-1)/2:v*w)-(used[pairkey(i,j)]||0);
 }
 if(Object.values(caps).some(v=>v<0))continue;
 stats.pair++;
 for(const [rH,rL] of selectsplit(F,G,false)){
  const c1=takecap(caps,[rH+10,...rL]);if(!c1)continue;
  const F1=rem(F,rL),G1=rem(G,[rH]);
  for(const [pH,pL] of selectsplit(F1,G1,true)){
   const c2=takecap(c1,[pH,...pL.map(w=>w+10)]);if(!c2)continue;
   const F2=rem(F1,[pH]),G2=rem(G1,pL);
   for(const [qH,qL] of selectsplit(F2,G2,true)){
    const c3=takecap(c2,[qH,...qL.map(w=>w+10)]);if(!c3)continue;
    const F3=rem(F2,[qH]),G3=rem(G2,qL),left=[];
    if(Array.from({length:n},(_,i)=>(F3[i]||0)===(G3[i]||0)).some(v=>!v))continue;
    for(const z of ks(F3))for(let t=0;t<F3[z];t++)left.push(z);
    if(Object.entries(cnt(left)).some(([j,t])=>t>c3[pairkey(Number(j),Number(j)+10)]))continue;
    stats.lastD++;
   }
  }
 }
}
const assert=require("node:assert/strict");
assert.deepEqual(stats,{part:21147,norm:6184,anchor:34,pair:34,lastD:0});
console.log("partitions / support / anchors / pair capacity / fourth-view profiles:",
            Object.values(stats).join(" / "));
