/* Offset sweep carried forward from ConsecutiveFive.js (Downard and Dot).
   Replay without dependencies: node verify.js */
/* Graph construction carried forward from ConsecutiveFive.js, Nolan Downard and Dot.
   Command: node verify.js. No dependencies. */
function certify(t){
  const S=[-1,0,1,2,3,4], F=[{d:Array(t).fill(0),P:[]}], N=new Map([[JSON.stringify([F[0].d,[]]),0]]), E=[], Z=[];
  function add(d,P){
    P.sort((a,b)=>a[0]-b[0]); const k=JSON.stringify([d,P]);
    if(!N.has(k)){N.set(k,F.length);F.push({d,P});}
    return N.get(k);
  }
  for(let i=0;i<F.length;i++){
    const {d,P}=F[i];
    for(const a of S)for(const b of S){
      if((a===b&&a!==-1)||(Math.min(a,b)===-1&&a!==b)) continue;
      const dd=[...d,0]; let pp=P.map(x=>[...x]);
      if(a>=0){
        if((dd[a]&1)||(dd[b]&2))continue;
        dd[a]|=1; dd[b]|=2;
        const L=pp.find(x=>x[1]===a),R=pp.find(x=>x[0]===b);
        if(L&&L===R){if(P.length===1)Z.push([i,a,b]);continue;}
        pp=pp.filter(x=>x!==L&&x!==R); pp.push([L?L[0]:a,R?R[1]:b]);
      }
      if(dd[0]!==0&&dd[0]!==3)continue;
      E.push([i,add(dd.slice(1),pp.map(([x,y])=>[x-1,y-1])),a,b]);
    }
  }


  return [...E,...Z.map(([u,a,b])=>[u,49,a,b])];
}
const E=certify(4).map(([u,v,a,b])=>({u,v,a,b,d:[0,3,4].map(j=>+(a===j)-+(b===j)),n:+(a>=0)}));
const assert=(x,msg)=>{if(!x)throw Error(msg);};
const H=[0,-2,2,6,-6,0,5,-7,-3,2,-10,-6,-2,2,5,-4,4,-6,-2,-1,8,0,7,-3,0,2,-6,1,-8,-5,6,-3,5,-4,-2,0,0,-8,-7,3,3,-10,-4,10,0,2,-3,7,-5,-6];
assert(E.length===217 && H[0]===0 && H[49]===-6,"counts/endpoints");
for(const e of E) {
  e.s=2*e.n+6*e.d[0]-e.d[1]-4*e.d[2]+H[e.u]-H[e.v];
  assert(e.s>=0,"negative slack");
}
const q=[[0,0,0,0,0]], seen=new Set(q.map(String));
for(const [u,n,x,y,z] of q)for(const e of E)if(e.u===u&&e.s===0) {
  const next=[e.v,n+e.n,x+e.d[0],y+e.d[1],z+e.d[2]];
  const [v,N,X,Y,Z]=next;
  if(N>8||Math.max(Math.abs(X+4),Math.abs(Y+2),Math.abs(Z))>8-N)continue;
  if(!seen.has(String(next))){seen.add(String(next));q.push(next);}
}
assert(q.length===50&&!seen.has("49,8,-4,-2,0"),"exception");
const W={"entry1":"13 10","exit1":"10","entry4":"14 10 10","exit4":"20 04 10 40 12 13 23 40 12 13 23 40 12 14 s 10 10","pump":"20 04 10 40 12 13 23 40 12 14 s 10","exception":"14 10 40 12 13 24 40 13 10"};
const words=(m)=>m===2?W.exception:
  m%2===1?[W.entry1,...Array((m-1)/2).fill(W.pump),W.exit1].join(" "):
  [W.entry4,...Array((m-4)/2).fill(W.pump),W.exit4].join(" ");
function directCheck(m){
  const U=new Map(), V=new Map(), p=[0,0,0,0,0], rows=new Set();
  const add=(map,c,r)=>{assert(!map.has(c),"column used twice by one sign");map.set(c,r);};
  words(m).split(" ").forEach((ab,r)=>{
    if(ab==="s")return;
    const [a,b]=Array.from(ab,Number);
    rows.add(r);p[a]++;p[b]--;
    add(U,r+a,r);add(V,r+b,r);
  });
  const to=new Map();for(const [c,r] of U){assert(V.has(c),"unpaired col");to.set(r,V.get(c));}
  let k=[...rows][0], seen=new Set();
  while(!seen.has(k)){assert(rows.has(k),"nonrow");seen.add(k);k=to.get(k);}
  assert(k===[...rows][0]&&seen.size===rows.size,"multiple cycles");
  assert(String(p)===String([-2*m,3*m,0,-m,0]),"profile");
  assert(rows.size===(m===2?9:Math.ceil((11*m-6)/2)),"length");
}
for(let m=1;m<=256;m++)directCheck(m);
console.log(JSON.stringify({edges:E.length,exceptionRegion:q.length,directGeometryReplays:256,terminalHeight:-6}));
