#!/usr/bin/env node
"use strict";
// Count-only complete pattern screen for three identical regular D profiles and one zero D.
function* rgs(n,a=[0],m=0) {if(a.length===n){yield a;return;}for(let j=0;j<=m+1;j++)yield* rgs(n,[...a,j],Math.max(j,m));}
const inc=(obj,i,n=1)=>obj[i]=(obj[i]||0)+n;
function cnt(A){const o={}; for(const i of A)inc(o,i);return o;}
const ks=o=>Object.keys(o).map(Number);
const pairkey=(a,b)=>Math.min(a,b)*22+Math.max(a,b);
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
    needed=s*11+w;
   }
  }
 }
 return needed;
}
function rem(A,B){const t={...A};for(const i of B){if(!t[i])return null;t[i]--;}return t;}
function takecap(C,L){const d=pairC(L),R={...C};for(const j of ks(d)){if(d[j]>(R[j]||0))return null;R[j]-=d[j];}return R;}
function* select(A,n,j=0){if(!n){yield [];return;}for(const i of ks(A))if(i>=j&&A[i]>0){const R={...A,[i]:A[i]-1};for(const L of select(R,n-1,i))yield [i,...L];}}
function* selectsplit(F,G,posHeavy){const X=posHeavy?F:G,Y=posHeavy?G:F;for(const h of select(X,1))for(const l of select(Y,2))if(!l.includes(h[0]))yield [h[0],l];}

const stats={rgs:0,local:0,anchor:0,pairs:0,zero:0},out=[];
for(const seq of rgs(11)){
 stats.rgs++;
 const [a,b,K,Q,c,d,R,e,f,...S]=seq;
 if(K===a||K===b||Q===c||Q===d||R===e||R===f||Q===R)continue;
 const F=cnt([a,b,Q,R,...S]),G=cnt([K,c,d,e,f,...S]);
 const δ=sumvec(11,[a,b,Q,R],[K,c,d,e,f]);
 const k=size(δ)[0];if(k!==2&&k!==3)continue;
 stats.local++;
 const P=anchor([[0,[a,b]],[1,[K]]],F,G),U=anchor([[0,[Q]],[1,[c,d]]],F,G),V=anchor([[0,[R]],[1,[e,f]]],F,G);
 if(Math.min(P,U,V)===-2)continue;
 const z=cnt([P,U,V].filter(x=>x>=0));
 if(ks(z).some(i=>z[i]>(i<11?F[i]||0:G[i-11]||0)))continue;
 stats.anchor++;
 const used={},caps={};
 for(const L of [[a,b,K+11],[Q,c+11,d+11],[R,e+11,f+11]])for(const [j,v] of Object.entries(pairC(L)))inc(used,j,v*3);
 for(const w of S)inc(used,pairkey(w,w+11),3);
 for(let i=0;i<22;i++)for(let j=i;j<22;j++){
  const v=i<11?F[i]||0:G[i-11]||0,w=j<11?F[j]||0:G[j-11]||0;
  caps[pairkey(i,j)]=(i===j?v*(v-1)/2:v*w)-(used[pairkey(i,j)]||0);
 }
 if(Object.values(caps).some(v=>v<0))continue;
 stats.pairs++;
 for(const [qH,qL] of selectsplit(F,G,true)){
  if((F[qH]||0)<2)continue;
  const f1=rem(F,[qH,qH]),g1=rem(G,[...qL,...qL]);
  if(!f1||!g1)continue;
  const row=[qH,...qL.map(w=>w+11)];
  const c1=takecap(caps,row);
  if(!c1)continue;
  const c2=takecap(c1,row);
  if(!c2)continue;
  for(const [pH,pL] of selectsplit(f1,g1,false)){
   const c3=takecap(c2,[pH+11,...pL]);if(!c3)continue;
   const f2=rem(f1,pL),g2=rem(g1,[pH]);
   if(Array.from({length:11},(_,i)=>(f2[i]||0)===(g2[i]||0)).some(v=>!v))continue;
   if(ks(f2).some(j=>f2[j]>c3[pairkey(j,j+11)]))continue;
   stats.zero++;
   if(out.length<5000)out.push({seq,qH,qL,pH,pL});
  }
 }
}
const assert=require("node:assert/strict");
assert.deepEqual(stats,{rgs:678570,local:135461,anchor:240,pairs:240,zero:8});
for(const {qH,qL,pH,pL} of out){
  assert.equal(qH,pH);
  assert.equal(qL[0],qL[1]);assert.equal(pL[0],pL[1]);
  assert.notEqual(qL[0],pL[0]);
}
console.log("equality partitions / local / anchors / pair capacity / final role setups:",
            Object.values(stats).join(" / "));
console.log("final role setups compatible with positive mass equality: 0");
