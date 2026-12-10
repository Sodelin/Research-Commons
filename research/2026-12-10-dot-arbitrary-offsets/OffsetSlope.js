function certify(t){
  const S=[-1,0,1,2,t], F=[{d:Array(t).fill(0),P:[]}], N=new Map([[JSON.stringify([F[0].d,[]]),0]]), E=[], Z=[];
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
  const k=t-3, w=(a,b)=>(a<0?0:k)-(2*k+1)*(Number(a===0)-Number(b===0))+(k*k+1)*(Number(a===t)-Number(b===t));
  const D=F.map((_,i)=>i===0?0:Infinity); let sweeps=0;
  for(;;){
    let changed=false; ++sweeps;
    for(const [i,j,a,b] of E)if(D[i]+w(a,b)<D[j]){D[j]=D[i]+w(a,b);changed=true;}
    if(!changed)break;
    if(sweeps>F.length)throw Error("negative cycle");
  }
  if(E.some(([i,j,a,b])=>!(D[j]<=D[i]+w(a,b)))||D[0]!==0||D.some(x=>!Number.isSafeInteger(x)))throw Error("dual failure");
  let terminal=Infinity;
  for(const [i,a,b] of Z)terminal=Math.min(terminal,D[i]+w(a,b));
  if(terminal!==-(2*k+1))throw Error("terminal mismatch");
  return {t,states:F.length,edges:E.length,terminals:Z.length,sweeps,terminal};
}
for(let t=4;t<=10;t++) console.log(JSON.stringify(certify(t)));
