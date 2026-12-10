// Standalone exact replay for D={0,1,2,4,6}. Run: node verify-sparse.js
const assert = (x, msg) => { if (!x) throw Error(msg) };
const eq = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const D = [0,1,2,4,6], C = [2,4,6], W = 6, labels = [-1,...D];
const states = [[Array(W).fill(0),[]]];
const ids = new Map([[JSON.stringify(states[0]),0]]);
const continuing = [], terminal = [];
function id(occupancy, paths) {
  paths.sort((x,y) => x[0]-y[0]);
  const key = JSON.stringify([occupancy,paths]);
  if (!ids.has(key)) { ids.set(key,states.length); states.push([occupancy,paths]); }
  return ids.get(key);
}
for (let u=0; u<states.length; u++) {
  const [occ,paths] = states[u];
  for (const a of labels) for (const b of labels) {
    if (a<0 ? b>=0 : b<0 || a===b) continue;
    const next = [...occ,0];
    let ps = paths.map(p => [...p]);
    if (a >= 0) {
      if (next[a]&1 || next[b]&2) continue;
      next[a] |= 1; next[b] |= 2;
      const left = ps.find(p => p[1]===a), right = ps.find(p => p[0]===b);
      if (left && left===right) { if (ps.length===1) terminal.push([u,a,b]); continue; }
      ps = ps.filter(p => p!==left && p!==right);
      ps.push([left ? left[0]:a, right ? right[1]:b]);
    }
    if (next[0]!==0 && next[0]!==3) continue;
    continuing.push([u,id(next.slice(1),ps.map(([x,y]) => [x-1,y-1])),a,b]);
  }
}
const fin = states.length, hub = 1;
const edges = [...continuing,...terminal.map(([u,a,b]) => [u,fin,a,b])]
  .map(([u,v,a,b]) => ({u,v,a,b,word:a<0?"s":String(a)+b, n:Number(a>=0),
                       d:C.map(j => Number(a===j)-Number(b===j))}));
assert(fin===813 && continuing.length===3113 && terminal.length===72,"graph counts");
const adj = Array.from({length:fin+1},()=>[]), rev = Array.from({length:fin+1},()=>[]);
for (const e of edges) { adj[e.u].push(e); rev[e.v].push(e.u); }
const byState = adj.map(es => new Map(es.map(e => [e.word,e])));
function distance(forward,s) {
  const dist = Array(fin+1).fill(Infinity), queue=[s]; dist[s]=0;
  for (const u of queue) for (const v of forward ? adj[u].map(e=>e.v):rev[u]) {
    if (!Number.isFinite(dist[v])) { dist[v]=dist[u]+1; queue.push(v); }
  }
  return dist;
}
const radii = [true,false].map(dir => Math.max(...distance(dir,hub).slice(1,fin)));
assert(eq(radii,[9,8]),"strong connectivity and hub radii");
const pumps = [
  [[1,0,0],4,"40 01 04 21 s"],
  [[-1,0,0],4,"40 02 14 s 10"],
  [[0,1,0],6,"60 01 06 41 01 01 s"],
  [[0,-1,0],6,"60 04 16 10 10 s 10"],
  [[0,0,1],9,"40 01 04 21 61 s 01 01 01 02"],
  [[0,0,-1],9,"20 04 10 40 12 16 s 10 10 10"],
];
function walk(start,words) {
  let u=start,n=0,d=[0,0,0];
  for (const w of words) {
    const e=byState[u].get(w);
    assert(e,"missing transition "+u+" "+w);
    u=e.v; n+=e.n; d=d.map((x,j)=>x+e.d[j]);
  }
  return [u,n,d];
}
assert(eq(walk(0,["12"]),[hub,1,[-1,0,0]]),"entry");
assert(eq(walk(hub,["20","01"]),[fin,2,[1,0,0]]),"exit");
for (const [d,n,source] of pumps) assert(eq(walk(hub,source.split(" ")),[hub,n,d]),"hub pump");
function geometry(words,z,n) {
  const U=new Map(), V=new Map(), rows=new Set(), p=new Map;
  for (const [r,w] of words.entries()) {
    if (w==="s") continue;
    const [a,b]=Array.from(w,Number);
    assert(D.includes(a)&&D.includes(b)&&a!==b&&!U.has(r+a)&&!V.has(r+b),"offset or degree");
    U.set(r+a,r); V.set(r+b,r); rows.add(r);
    p.set(a,(p.get(a)??0)+1); p.set(b,(p.get(b)??0)-1);
  }
  const next=new Map();
  for (const [c,r] of U) { assert(V.has(c),"unmatched column"); next.set(r,V.get(c)); }
  const start=rows.values().next().value, seen=new Set();
  let u=start;
  while (!seen.has(u)) { assert(next.has(u),"successor"); seen.add(u); u=next.get(u); }
  const [x,y,w]=z;
  assert(u===start && seen.size===rows.size && n===rows.size,"single cycle or cost");
  assert(eq(D.map(k=>p.get(k)??0),[x+3*y+5*w,-2*x-4*y-6*w,x,y,w]),"full signed profile");
}
let geometries=0;
for (let x=-4;x<=4;x++) for (let y=-4;y<=4;y++) for (let w=-4;w<=4;w++) {
  const z=[x,y,w], words=["12"];
  for (let j=0;j<3;j++) if (z[j]) {
    const source = pumps[2*j+Number(z[j]<0)][2].split(" ");
    for (let k=0;k<Math.abs(z[j]);k++) words.push(...source);
  }
  words.push("20","01");
  geometry(words,z,3+4*Math.abs(x)+6*Math.abs(y)+9*Math.abs(w)); geometries++;
}
const ray=[2,-1,0];
assert(eq(walk(0,["24","s","20"]),[fin,2,ray]),"ray base");
assert(eq(walk(21,["24","20"]),[21,2,ray]),"off-path ray return");
assert(byState[0].get("24").v===5&&byState[5].get("s").v===13&&
  byState[13].get("20").v===fin&&byState[21].get("24").v===91&&
  byState[91].get("20").v===21,"ray support states");
let gapGeometries=0;
for (let m=1;m<=128;m++) {
  const words=m===1?["24","s","20"]:["14",...Array.from({length:m-1},()=>["20","24"]).flat(),"20","21"];
  geometry(words,[2*m,-m,0],m===1?2:2*m+1); gapGeometries++;
}
const lower=9*2*813, upper=3+3*(9+8)+9*(3*2*812+2*3*(9+8));
assert(eq([lower,upper],[14634,44820]),"comparison constants");
console.log(JSON.stringify({states:fin+1,interior:fin-1,continuing:continuing.length,
  terminal:terminal.length,transitions:edges.length,hubRadii:radii,unitReturns:pumps.length,
  directGeometries:geometries,gapGeometries,errorBounds:[lower,upper]}));
