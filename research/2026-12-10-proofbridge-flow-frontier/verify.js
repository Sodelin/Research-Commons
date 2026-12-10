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

  const inner=E.filter(([u,v])=>u>0&&v>0);
  const fail=msg=>{throw Error(msg)};
  if(F.length!==49||E.length!==181||Z.length!==36||inner.length!==168||E.some(([u,v])=>u!==0&&v===0)) fail("graph counts");
  function bfs(reverse){
    const q=[6], dist=new Map([[6,0]]);
    for(const u of q)for(const e of inner)if(e[reverse?1:0]===u){
      const v=e[reverse?0:1];
      if(!dist.has(v)){q.push(v);dist.set(v,dist.get(u)+1);}
    }
    return [q.length,Math.max(...dist.values())];
  }
  if(String(bfs(false))!=="48,5"||String(bfs(true))!=="48,6") fail("two-sided reachability");
  const height=[0,-1,3,7,-5,0,3,-9,-3,3,-9,-5,-1,3,6,-3,5,-5,-1,0,9,1,7,-2,1,3,-5,0,-7,-4,7,-2,3,-3,-1,1,0,-7,-6,4,1,-9,-3,7,-1,1,-2,3,-11];
  const units=[[1,4,2,0],[2,1,1,0],[3,2,1,0],[4,3,0,4],[13,17,4,0],[15,19,1,3],[15,25,1,4],[17,15,1,2],[19,13,2,3],[24,15,1,0],[25,24,4,2]];
  const diff=(a,b,j)=>Number(a===j)-Number(b===j);
  const w=(a,b)=>Number(a>=0);
  if(inner.some(([u,v,a,b])=>height[v]-height[u]-6*diff(a,b,0)+diff(a,b,3)+4*diff(a,b,4)>2*w(a,b))) fail("dual");
  const flow=Array(49).fill(0), sums=[0,0,0,0];
  for(const [u,v,a,b] of units){
    if(!inner.some(e=>String(e)===String([u,v,a,b])))fail("not an edge");
    flow[u]--;flow[v]++;
    [0,3,4].forEach((k,j)=>sums[j]+=diff(a,b,k));sums[3]+=w(a,b);
  }
  if(flow.some(Boolean)||String(sums)!=="-4,-2,0,11")fail("primal");
  return {states:F.length,edges:E.length,terminal:Z.length,innerEdges:inner.length,rootOut:bfs(false),rootIn:bfs(true),fractionalSlope:"11/2"};
}
console.log(JSON.stringify(certify(4)));
