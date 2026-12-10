'use strict';
const assert=require('node:assert/strict');

// Mark order: unmarked, straight right, straight left, turn right, turn left.
const RIGHT=[[0,0],[1,0],[0,1],[1,1],[0,0]];
const LEFT =[[0,0],[1,0],[0,1],[0,0],[1,1]];
const M=5, WIN=M**4, DROP=M**3, U=6, STRIDE=2*U*U;
const states=WIN*STRIDE, BLANK=2*U+2;
const shape=Array.from({length:WIN},(_,k)=>{
 const mark=Array(4);
 for(let i=3;i>=0;i--){mark[i]=k%M;k=Math.floor(k/M);}
 let A=0,B=0;
 for(let i=0;i<4;i++){
  const [a,b]=(i<2?RIGHT:LEFT)[mark[i]];
  A+=a;B+=b;
 }
 return {A,B,prev:mark[1],here:mark[2],min:Math.max(1,A,B)};
});
const straight=j=>j===1||j===2;
function outgoing(s,emit) {
 const w=Math.floor(s/STRIDE), t=s%STRIDE;
 const um=Math.floor(t/(2*U)), u=(t>>>1)%U, zm=t&1;
 const C=shape[w];
 for(let digit=0;digit<M;digit++){
  const nw=(w%DROP)*M+digit, D=shape[nw];
  for(let v=D.min;v<=D.min+1;v++){
   const pair=straight(C.prev)&&straight(C.here)&&C.prev!==C.here&&um===1&&v===1;
   if(pair&&!zm)continue;
   const blocked=u===C.A&&u===C.B&&v===D.A&&v===D.B;
   const noPlusIn=u===C.B&&v===D.A, noPlusOut=u===C.A&&v===D.B;
   const force=pair||blocked||straight(C.here)&&u===1&&v===1
      ||C.here!==0&&(noPlusIn||noPlusOut);
   for(let z=Number(force);z<=1;z++){
    const dest=nw*STRIDE+2*U*u+2*v+z;
    const cost=v-1+z-Number(C.here!==0);
    emit(dest,cost);
   }
  }
 }
}

// The relaxations only find integer labels. A separate pass checks closure
// and the potential inequality on every outgoing edge of every reached state.
const MISSING=999999;
const h=new Int32Array(states).fill(MISSING), inQ=new Uint8Array(states);
const work=[BLANK]; h[BLANK]=0; inQ[BLANK]=1;
let visits=0;
for(let head=0;head<work.length;head++){
 const s=work[head]; inQ[s]=0;
 outgoing(s,(d,w)=>{
  assert(++visits<=3000000);
  if(h[s]+w<h[d]){
   h[d]=h[s]+w;
   if(!inQ[d]){inQ[d]=1;work.push(d);}
  }
 });
}
let reached=0,edges=0,lo=0,hi=0;
for(let s=0;s<states;s++)if(h[s]!==MISSING){
 reached++;lo=Math.min(lo,h[s]);hi=Math.max(hi,h[s]);
 outgoing(s,(d,w)=>{
  assert(h[d]!==MISSING);
  assert(h[d]<=h[s]+w);
  edges++;
 });
}
assert.equal(h[BLANK],0);
assert.equal(reached,7113);
console.log(JSON.stringify({states,reached,edges,blank:h[BLANK],lo,hi,visits}));
