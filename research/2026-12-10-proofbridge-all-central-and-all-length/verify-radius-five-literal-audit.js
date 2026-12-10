const assert = require('node:assert/strict');

function verifyRadiusFive(expectedStates,expectedEdges) {
 const R=5,width=11,B=width+2,D=2*(R-2);
 const q=Array.from({length:width},(_,i)=>i===R?0:2*R-2-Math.abs(i-R));
 const pw=Array.from({length:width},(_,i)=>32**i);
 assert(Number.isSafeInteger(pw[width-1]));
 const CAP=1200000,VISITCAP=95000000;
 // Codes 0 empty, 1 double, 2+j plus endpoint paired to j, B+j minus endpoint paired to j.
 // Current top column is always empty, so 10 digits suffice and fit in a safe integer.
 const keys=[0,-1], ids=new Map([[0,0],[-1,1]]);
 const h=[0,-Infinity],inQ=new Uint8Array(CAP);
 let queue=[0],head=0,scans=0,visits=0;
 inQ[0]=1;
 const codes=new Int8Array(width), shift=new Int8Array(width),
       plus=new Int8Array(width), minus=new Int8Array(width);
 function next(u, emit) {
  let z=keys[u];
  if(z<0)return;
  let base=0,nP=0,nM=0,nEnds=0;
  for(let i=0;i<width;i++){
   const c=z%32;z=Math.floor(z/32);codes[i]=c;
   if(c>=2)nEnds++;
   const s=c<2?c:c-1;shift[i]=s;
   if(i)base+=s*pw[i-1];
   if(c===0||c>=B)plus[nP++]=i;
   if(c===0||(c>=2&&c<B))minus[nM++]=i;
  }
  const front=codes[0];
  if(front<2)emit(base,0);
  for(let ai=0;ai<nP;ai++)for(let bi=0;bi<nM;bi++){
   const a=plus[ai],b=minus[bi];
   if(a===b||((front<2)!==(a!==0&&b!==0)))continue;
   const ac=codes[a],bc=codes[b],x=ac===0?-1:ac-B,y=bc===0?-1:bc-2;
   const w=q[a]-q[b]-D;
   if(x===b){if(nEnds===2)emit(-1,w);continue;}
   const X=x<0?a:x,Y=y<0?b:y;
   let v=base;
   if(a)v+=((x<0?1+Y:1)-shift[a])*pw[a-1];
   if(b)v+=((y<0?B+X-1:1)-shift[b])*pw[b-1];
   if(x>0)v+=(1+Y-shift[x])*pw[x-1];
   if(y>0)v+=(B+X-1-shift[y])*pw[y-1];
   emit(v,w);
  }
 }
 // Independent unpacked reference, used only in the audit pass.
 const ST=new Int8Array(width), PT=new Int8Array(width),
       STN=new Int8Array(width), PTN=new Int8Array(width);
 function nextLiteral(u, emit) {
  let key=keys[u];if(key<0)return;
  let nEnds=0;
  for(let i=0;i<width;i++){
   const c=key%32;key=Math.floor(key/32);
   ST[i]=c===0?0:c===1?3:c<B?1:2;
   PT[i]=c<2?-1:c<B?c-2:c-B;
   if(PT[i]>=0)nEnds++;
  }
  function shifted(S,P) {
   let out=0;
   for(let i=1;i<width;i++){
    const s=S[i], j=P[i]-1;
    out+=(s===0?0:s===3?1:s===1?2+j:B+j)*pw[i-1];
   }
   return out;
  }
  for(let i=0;i<width;i++)if(PT[i]>=0){
   assert(PT[i]!==i&&PT[i]<width&&PT[PT[i]]===i);
   assert(ST[i]+ST[PT[i]]===3);
  }
  if(ST[0]===0||ST[0]===3)emit(shifted(ST,PT),0);
  for(let a=0;a<width;a++)for(let b=0;b<width;b++){
   if(a===b||(ST[a]&1)||(ST[b]&2))continue;
   const x=PT[a],y=PT[b],w=q[a]-q[b]-D;
   if(x===b){
    if(nEnds===2)emit(-1,w);
    continue;
   }
   STN.set(ST);PTN.set(PT);
   STN[a]|=1;STN[b]|=2;
   if(STN[0]===1||STN[0]===2)continue;
   const X=x<0?a:x,Y=y<0?b:y;
   PTN[a]=-1;PTN[b]=-1;PTN[X]=Y;PTN[Y]=X;
   emit(shifted(STN,PTN),w);
  }
 }
 function discover(v) {
  let i=ids.get(v);
  if(i!==undefined)return i;
  i=keys.length;assert(i<CAP);ids.set(v,i);keys.push(v);h.push(-Infinity);return i;
 }
 while(head<queue.length){
  const u=queue[head++];inQ[u]=0;scans++;
  next(u,(key,w)=>{
   assert(++visits<=VISITCAP);
   const v=discover(key),value=h[u]+w;
   if(h[v]<value){
    h[v]=value;
    if(!inQ[v]){inQ[v]=1;queue.push(v);}
   }
  });
  if(head===262144){queue=queue.slice(head);head=0;}
 }
 let edges=0,hMin=0,hMax=0;
 const packedKeys=[],packedWeights=[];
 for(let u=0;u<keys.length;u++){
  assert(Number.isSafeInteger(h[u]));
  hMin=Math.min(hMin,h[u]);hMax=Math.max(hMax,h[u]);
  packedKeys.length=0;packedWeights.length=0;
  next(u,(key,w)=>{packedKeys.push(key);packedWeights.push(w);});
  let i=0;
  nextLiteral(u,(key,w)=>{
   assert.equal(key,packedKeys[i]);assert.equal(w,packedWeights[i]);i++;
   const v=ids.get(key);assert(v!==undefined);assert(h[u]+w<=h[v]);edges++;
  });
  assert.equal(i,packedKeys.length);
 }
 if(expectedStates!==undefined)assert.equal(keys.length,expectedStates);
 if(expectedEdges!==undefined)assert.equal(edges,expectedEdges);
 assert.equal(h[0],0);assert.equal(h[1],2);
 return {R,states:keys.length,edges,q,D,hMin,hMax,hTerminal:h[1],scans,visits,literalTransitionAudit:true};
}
console.log(JSON.stringify(verifyRadiusFive(751682, 10025947)));
