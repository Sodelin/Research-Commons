'use strict';
const assert=require('node:assert/strict');
function sweep(width,allowed) {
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
  for(const a of allowed)for(const b of allowed){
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
const data=[
 {
  "a": 3,
  "q": [
   0,
   0,
   4,
   6,
   7
  ],
  "d": 1,
  "T": 2,
  "states": 222,
  "edges": 909,
  "per": 1,
  "pumpCost": 6,
  "seeds": [
   {
    "M": 1,
    "N": 4,
    "path": [
     "41",
     "01",
     "01",
     "01"
    ],
    "at": 1,
    "state": 7,
    "loop": [
     "01",
     "03",
     "41",
     "s",
     "05",
     "31",
     "s",
     "51",
     "s"
    ]
   }
  ]
 },
 {
  "a": 4,
  "q": [
   0,
   0,
   20,
   27,
   31
  ],
  "d": 4,
  "T": 7,
  "states": 1034,
  "edges": 4081,
  "per": 4,
  "pumpCost": 27,
  "seeds": [
   {
    "M": 1,
    "N": 5,
    "path": [
     "51",
     "01",
     "01",
     "01",
     "01"
    ],
    "at": 1,
    "state": 7,
    "loop": [
     "01",
     "01",
     "04",
     "51",
     "51",
     "06",
     "04",
     "51",
     "51",
     "s",
     "04",
     "01",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s"
    ]
   },
   {
    "M": 2,
    "N": 12,
    "path": [
     "51",
     "01",
     "01",
     "04",
     "51",
     "s",
     "s",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s",
     "01",
     "01",
     "01",
     "01"
    ],
    "at": 1,
    "state": 7,
    "loop": [
     "01",
     "01",
     "04",
     "51",
     "51",
     "06",
     "04",
     "51",
     "51",
     "s",
     "04",
     "01",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s"
    ]
   },
   {
    "M": 3,
    "N": 19,
    "path": [
     "51",
     "01",
     "01",
     "04",
     "51",
     "s",
     "s",
     "04",
     "51",
     "s",
     "s",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s",
     "01",
     "01",
     "01",
     "01"
    ],
    "at": 1,
    "state": 7,
    "loop": [
     "01",
     "01",
     "04",
     "51",
     "51",
     "06",
     "04",
     "51",
     "51",
     "s",
     "04",
     "01",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s"
    ]
   },
   {
    "M": 4,
    "N": 26,
    "path": [
     "41",
     "01",
     "04",
     "51",
     "51",
     "06",
     "04",
     "51",
     "51",
     "s",
     "04",
     "01",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s",
     "01",
     "01",
     "01",
     "01"
    ],
    "at": 1,
    "state": 4,
    "loop": [
     "01",
     "04",
     "51",
     "51",
     "06",
     "04",
     "51",
     "51",
     "s",
     "04",
     "01",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s",
     "01",
     "01",
     "06",
     "41",
     "s",
     "s",
     "61",
     "s",
     "01"
    ]
   }
  ]
 },
 {
  "a": 5,
  "q": [
   0,
   0,
   12,
   15,
   17
  ],
  "d": 2,
  "T": 3,
  "states": 5066,
  "edges": 19501,
  "per": 2,
  "pumpCost": 15,
  "seeds": [
   {
    "M": 1,
    "N": 6,
    "path": [
     "61",
     "01",
     "01",
     "01",
     "01",
     "01"
    ],
    "at": 2,
    "state": 4,
    "loop": [
     "01",
     "01",
     "05",
     "71",
     "51",
     "01",
     "05",
     "01",
     "01",
     "61",
     "s",
     "01",
     "01",
     "07",
     "51",
     "s",
     "s",
     "s",
     "61",
     "s"
    ]
   },
   {
    "M": 2,
    "N": 14,
    "path": [
     "61",
     "01",
     "01",
     "01",
     "05",
     "61",
     "s",
     "s",
     "s",
     "07",
     "51",
     "s",
     "s",
     "s",
     "71",
     "s",
     "01",
     "01",
     "01",
     "01",
     "01"
    ],
    "at": 2,
    "state": 4,
    "loop": [
     "01",
     "01",
     "05",
     "71",
     "51",
     "01",
     "05",
     "01",
     "01",
     "61",
     "s",
     "01",
     "01",
     "07",
     "51",
     "s",
     "s",
     "s",
     "61",
     "s"
    ]
   }
  ]
 }
];
function hist(a,m){return new Map([[0,a*m],[1,-(a+1)*m],[a,0],[a+1,m],[a+2,0]]);}
function same(p,q){for(const [v,k] of p)assert.equal(k||0,q.get(v)||0);for(const [v,k] of q)assert.equal(k||0,p.get(v)||0);}
function literal(word,want,N){
 const plus=new Map(),minus=new Map(),p=new Map();
 word.forEach((x,i)=>{if(x!=='s'){
  const a=Number(x[0]),b=Number(x[1]),cp=i+a,cm=i+b;
  assert(!plus.has(cp)&&!minus.has(cm));plus.set(cp,i);minus.set(cm,i);
  p.set(a,(p.get(a)||0)+1);p.set(b,(p.get(b)||0)-1);
 }});
 same(p,want);assert.equal(plus.size,N);assert.equal(minus.size,N);
 for(const c of plus.keys())assert(minus.has(c));
 const through=new Map([...plus].map(([c,r])=>[r,minus.get(c)])),first=through.keys().next().value;
 const orbit=new Set();let r=first;
 while(!orbit.has(r)){assert(through.has(r));orbit.add(r);r=through.get(r);}
 assert.equal(r,first);assert.equal(orbit.size,N);
}
const receipt=[];let witnessed=0;
for(const C of data){
 const a=C.a, S=[0,1,a,a+1,a+2],W=a+3,q=Array(W).fill(0);
 S.forEach((t,i)=>q[t]=C.q[i]);
 const {states,edges,terminal}=sweep(W,S);assert.equal(states.length,C.states);assert.equal(edges.length,C.edges);
 const adj=Array.from({length:states.length},()=>[]);
 for(const e of edges)adj[e.u].push({...e,w:e.a<0?0:q[e.a]-q[e.b]-C.d});
 const h=Array(states.length).fill(-Infinity), inQ=new Uint8Array(states.length),todo=[0];h[0]=0;inQ[0]=1;
 for(let i=0;i<todo.length;i++){
  assert(i<=20*states.length);
  const u=todo[i];inQ[u]=0;
  for(const e of adj[u])if(h[e.v]<h[u]+e.w){
   h[e.v]=h[u]+e.w;if(!inQ[e.v]){inQ[e.v]=1;todo.push(e.v);}
  }
 }
 assert(h.every(Number.isSafeInteger));assert.equal(h[0],0);assert.equal(h[terminal],C.T);
 for(const set of adj)for(const e of set)assert(h[e.v]>=h[e.u]+e.w);
 function follow(word,u=0){
  const p=new Map();let n=0,tight=true;
  for(const x of word){
   const a=x==='s'?-1:Number(x[0]),b=x==='s'?-1:Number(x[1]),choices=adj[u].filter(e=>e.a===a&&e.b===b);
   assert.equal(choices.length,1);const e=choices[0];
   if(a>=0){n++;p.set(a,(p.get(a)||0)+1);p.set(b,(p.get(b)||0)-1);}
   tight=tight&&h[e.v]===h[u]+e.w;u=e.v;
  }
  return {u,p,n,tight};
 }
 for(const s of C.seeds){
  const state=follow(s.path.slice(0,s.at)).u;
  assert.equal(state,s.state);
  const f=follow(s.path),p=follow(s.loop,state);
  assert.equal(f.u,terminal);assert.equal(f.n,s.N);same(f.p,hist(a,s.M));
  assert.equal(p.u,state);assert.equal(p.n,C.pumpCost);assert(p.tight);same(p.p,hist(a,C.per));
  assert.equal(s.N,Math.ceil((q[a+1]*s.M-C.T)/C.d));
 }
 for(let m=1;m<=96;m++){
  const s=C.seeds[(m-1)%C.per],r=(m-s.M)/C.per,w=s.path.slice(0,s.at);
  assert(Number.isInteger(r)&&r>=0);
  for(let k=0;k<r;k++)w.push(...s.loop);
  w.push(...s.path.slice(s.at));
  literal(w,hist(a,m),Math.ceil((q[a+1]*m-C.T)/C.d));witnessed++;
 }
 receipt.push({a,states:states.length,edges:edges.length,terminal:h[terminal],period:C.per});
}
console.log(JSON.stringify({receipt,physicalWitnesses:witnessed}));
