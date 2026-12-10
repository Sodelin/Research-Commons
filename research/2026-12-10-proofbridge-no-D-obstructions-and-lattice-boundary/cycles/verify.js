const assert = require('node:assert/strict');

function verifyCycle(rows,plus,minus,m) {
  const N=rows.length;
  assert.equal(N,plus.length); assert.equal(N,minus.length);
  assert.equal(new Set(rows).size,N);
  const cp=rows.map((r,i)=>r+plus[i]),cm=rows.map((r,i)=>r+minus[i]);
  assert.equal(new Set(cp).size,N); assert.equal(new Set(cm).size,N);
  cp.forEach((c,i)=>assert.equal(c,cm[(i+1)%N]));
  const hist=new Map();
  plus.forEach(a=>hist.set(a,(hist.get(a)||0)+1));
  minus.forEach(b=>hist.set(b,(hist.get(b)||0)-1));
  hist.forEach((v,k)=>assert.equal(v,k===1?-2*m:k===0||k===2?m:0));
  assert.equal(hist.get(0),m);assert.equal(hist.get(1),-2*m);assert.equal(hist.get(2),m);
}

function ladder(R) {
 const m=2*R-2,t=R+1, B=[[t,1,R-3],[t,1,3-R],[t,1,R-2],
     [2,t,-1],[2,t,-1],[2,t,1-R]];
 const steps=[];
 for(const [a,b,l] of B) {
  steps.push([a,b]);
  for(let i=0;i<Math.abs(l);i++) steps.push([l>0?2:0,1]);
 }
 const rows=[],plus=[],minus=steps.map((_,i)=>steps[(i+steps.length-1)%steps.length][1]);
 let r=0;
 for (const [a,b] of steps) { rows.push(r);plus.push(a);r+=a-b; }
 assert.equal(r,0);assert.equal(rows.length,2*m+3);
 verifyCycle(rows,plus,minus,m);
}

function sweep(width=4) {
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
  if(skip!==null)edges.push({u,v:once(skip),a:-1,b:-1,w:0});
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
    const w=Number(a===0)-Number(b===0)-Number(a===3)+Number(b===3);
    edges.push({u,v:once(next),a,b,w});
   }
  }
 }
 return {states,edges,terminal:ids.get(terminal)};
}
function oneSidedSweep(assert) {
 const {states,edges,terminal}=sweep();
 const h=Array(states.length).fill(-Infinity);h[0]=0;
 for(let j=1;j<states.length;j++)
  edges.forEach(({u,v,w})=>{h[v]=Math.max(h[v],h[u]+w);});
 edges.forEach(({u,v,w})=>assert(h[u]+w<=h[v]));
 assert.equal(h[0],0);assert.equal(h[terminal],1);
 return {states:states.length,edges:edges.length,terminal,h};
}

for(let R=3;R<=512;R++) ladder(R);
verifyCycle([0,2,3,4,5,1],[3,0,2,2,-1,0],[1,1,-1,1,1,3],2);
const oneSided=oneSidedSweep(assert);
assert.equal(oneSided.states,12);assert.equal(oneSided.edges,39);
console.log(JSON.stringify({ladderRadii:[3,512],doubleExtremeR2:true,oneSided}));
