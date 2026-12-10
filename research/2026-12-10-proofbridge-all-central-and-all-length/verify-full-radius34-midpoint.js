const assert=require('node:assert/strict');
function sweep(width) {
 const key=(status,partner)=>JSON.stringify([status,partner]);
 const initial=key(Array(width).fill(0),Array(width).fill(-1));
 const terminal='terminal';
 const states=[initial], ids=new Map([[initial,0]]), edges=[];
 const once=(name)=>{if(!ids.has(name)){ids.set(name,states.length);states.push(name);}return ids.get(name);};
 const advance=(status,partner)=>{
  if(status[0]===1||status[0]===2)return null;
  return key([...status.slice(1),0],[...partner.slice(1).map(x=>x<0?-1:x-1),-1]);
 };
 for(let u=0;u<states.length;u++){
  if(states[u]===terminal)continue;
  const [S,P]=JSON.parse(states[u]), skip=advance(S,P);
  if(skip!==null)edges.push({u,v:once(skip),a:-1,b:-1});
  for(let a=0;a<width;a++)for(let b=0;b<width;b++){
   if(a===b||(S[a]&1)||(S[b]&2))continue;
   const status=S.slice(),partner=P.slice(),x=P[a],y=P[b];
   status[a]|=1;status[b]|=2;
   let next=null;
   if(x===b){
    if(P.filter(t=>t>=0).length===2)next=terminal;
   } else {
    const X=x<0?a:x,Y=y<0?b:y;
    partner[a]=partner[b]=-1;partner[X]=Y;partner[Y]=X;
    next=advance(status,partner);
   }
   if(next!==null){
    edges.push({u,v:once(next),a,b});
   }
  }
 }
 return {states,edges,terminal:ids.get(terminal)};
}
function verify(R,expectedStates,expectedEdges) {
 const width=2*R+1,d=2*(R-2),q=Array.from({length:width},(_,i)=>i===R?0:2*R-2-Math.abs(i-R));
 const {states,edges,terminal}=sweep(width);
 assert.equal(states.length,expectedStates);assert.equal(edges.length,expectedEdges);
 const E=Array.from({length:states.length},()=>[]);
 for(const {u,v,a,b} of edges)E[u].push([v,a<0?0:q[a]-q[b]-d]);
 const h=Array(states.length).fill(-Infinity);h[0]=0;
 const queue=[0],present=new Uint8Array(states.length),steps=new Uint32Array(states.length);
 present[0]=1;
 for(let i=0;i<queue.length;i++){
  const u=queue[i];present[u]=0;assert(steps[u]++<states.length);
  for(const [v,w] of E[u])if(h[v]<h[u]+w){
   h[v]=h[u]+w;if(!present[v]){queue.push(v);present[v]=1;}
  }
 }
 assert(h.every(Number.isSafeInteger));
 assert.equal(h[0],0);assert.equal(h[terminal],2);
 for(const {u,v,a,b} of edges)assert(h[u]+(a<0?0:q[a]-q[b]-d)<=h[v]);
 return {R,states:states.length,edges:edges.length,q,d,hTerminal:h[terminal],hMin:Math.min(...h),hMax:Math.max(...h)};
}
console.log(JSON.stringify([verify(3,1042,7103),verify(4,25762,253801)]));
