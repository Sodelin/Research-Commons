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
  const d=(a,b,c)=>Number(a===c)-Number(b===c);
  const w=(a,b)=>Number(a>=0)-3*d(a,b,0)+3*d(a,b,3)+4*d(a,b,4);
  function potential(w, target){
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
  if(terminal!==target)throw Error("terminal mismatch");
  return {sweeps,terminal};
  }
  const first=potential(w,-1);
  const second=potential((a,b)=>Number(a>=0)+3*d(a,b,0)-4*d(a,b,3)-5*d(a,b,4),-2);
  const all=[...E,...Z.map(([i,a,b])=>[i,-1,a,b])];
  for(let m=1;m<=128;m++){
    const labels=m===1?["21","01"]:["41","01","04","21",...Array.from({length:m-2},()=>["41","24","01"]).flat(),"21"];
    let v=0;
    const p=Array(5).fill(0);
    for(const s of labels){
      const [a,b]=Array.from(s,Number);
      const f=all.find(([i,,aa,bb])=>i===v&&a===aa&&b===bb);
      if(!f)throw Error("missing witness transition");
      v=f[1]; ++p[a]; --p[b];
    }
    if(v!==-1||labels.length!==3*m-1||p.join()!==[m,-2*m,m,0,0].join())throw Error("wrong witness");
  }
  function replay(start, word) {
    const p=Array(5).fill(0);
    let v=start,n=0;
    for(const s of word.split(" ").filter(Boolean)){
      const [a,b]=s==="s"?[-1,-1]:Array.from(s,Number);
      const edge=all.find(([i,,aa,bb])=>i===v&&a===aa&&b===bb);
      if(!edge)throw Error("missing transition");
      v=edge[1];
      if(a>=0){++n;++p[a];--p[b];}
    }
    return {v,n,p};
  }
  const cmp=(x,y)=>x.join()===y.join();
  if(replay(0,"24").v!==6||replay(6,"41 s 12").v!==-1||!cmp(replay(0,"24 41 s 12").p,[0,0,0,0,0]))throw Error("neutral base");
  const loops=["21 41 s 04","42 10 13 s 30 04","42 10 s 02 30 04","21 23 40 s 04","42 10 42 02 13 s 30 04","21 24 20 41 s 04"];
  loops.forEach((word,i)=>{
    const {v,n,p}=replay(6,word), profile=[0,0,0];
    profile[Math.floor(i/2)]=i%2?-1:1;
    if(v!==6||!cmp([p[0],p[3],p[4]],profile)||n!==[3,5,5,4,7,5][i])throw Error("unit pump");
  });
  const Start="32 14 ",A="32 30 04 ",B="32 40 02 ",C="42 10 ",D="14 42 10 ",G="42 02 ",Zf="12";
  const checks=[[0,Start,25],[25,A,25],[25,B,15],[25,C,15],[15,D,15],[15,G,15],[15,Zf,-1]];
  for (const [i,word,j] of checks) if(replay(i,word).v!==j) throw Error("wrong pump endpoint");
  for(let m=1;m<=128;m++){
    const k=Math.floor((m-2)/2);
    const word=m===1?"32 42 02 12":m%2===0?Start+A.repeat(k)+B+D.repeat(k)+G.repeat(3*k+2)+Zf:Start+A.repeat(k+1)+C+D.repeat(k)+G.repeat(3*k+4)+Zf;
    const {v,n,p}=replay(0,word);
    if(v!==-1||n!==Math.max(4*m,6*m-2)||!cmp(p,[m,m,-4*m,m,m]))throw Error("second ray");
  }
  return {t,states:F.length,edges:E.length,terminals:Z.length,first,second,witnessesPerRay:128,unitPumps:6};
}
console.log(JSON.stringify(certify(4)));