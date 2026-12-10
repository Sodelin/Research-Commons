// Exact alternate angular incidence audit for the Gardner-ray peeling proof.
// node verify-pentagon-hub.js; no dependencies, no floating-point geometry.
const assert = (c,m)=>{if(!c)throw Error(m)};
const rays=[[1n,0n],[0n,1n],[2n,1n],[-1n,2n]];
const colors=[0,1,2,3];
const det=(u,v)=>u[0]*v[1]-u[1]*v[0];
const abs=x=>x<0n?-x:x;
function gcd(a,b){ while(b){[a,b]=[b,a%b];}return abs(a); }
function frac(n,d=1n){
  assert(d!==0n,"zero denominator");
  if(d<0n){n=-n;d=-d;}
  const g=gcd(n,d);
  return [n/g,d/g];
}
function equal(u,v){return u[0]===v[0]&&u[1]===v[1];}
function mult(u,n,d){return frac(u[0]*n,u[1]*d);}

function inspect(spokes,allowMissing){
  const pairs=[];
  for(let i=0;i<spokes.length;i++)
    for(let j=i+1;j<spokes.length;j++)pairs.push([i,j]);
  let raw=0,proper=0,consistent=0; const survivors=[];
  function visit(word){
    if(word.length<pairs.length){
      const [i,j]=pairs[word.length];
      const options=colors.filter(k=>k!==spokes[i]&&k!==spokes[j]);
      if(allowMissing)options.push(-1);
      for(const k of options)visit(word.concat(k));
      return;
    }
    raw++;
    const used=spokes.map(k=>new Set([k])),missing=spokes.map(()=>0);
    for(const [e,[i,j]] of pairs.entries()){
      const k=word[e];
      if(k<0){missing[i]++;missing[j]++;continue;}
      if(used[i].has(k)||used[j].has(k))return;
      used[i].add(k);used[j].add(k);
    }
    if(missing.some(n=>n>1))return;
    proper++;
    // Translate the hub to zero. Each t_i is nonzero; scale to t_0=1.
    const t=spokes.map(()=>null);
    t[0]=frac(1n);
    for(let pass=0;pass<spokes.length;pass++){
      for(const [e,[i,j]] of pairs.entries()){
        const k=word[e];
        if(k<0)continue;
        const ni=det(rays[spokes[i]],rays[k]),nj=det(rays[spokes[j]],rays[k]);
        assert(ni!==0n&&nj!==0n,"incident colors were not distinct");
        if(t[i]){
          const q=mult(t[i],ni,nj);
          if(t[j]&&!equal(t[j],q))return;
          t[j]=q;
        }
        if(t[j]){
          const q=mult(t[j],nj,ni);
          if(t[i]&&!equal(t[i],q))return;
          t[i]=q;
        }
      }
    }
    assert(t.every(Boolean),"expected connected leaf graph");
    consistent++; survivors.push({word,t:t.map(x=>x.map(String))});
  }
  visit([]);
  return {raw,proper,consistent,survivors};
}
const pentagon=inspect(colors,true);
assert(pentagon.raw===729&&pentagon.proper===6&&pentagon.consistent===0,"pentagon census");
const quadrilateral=colors.map(skip=>inspect(colors.filter(k=>k!==skip),false));
assert(quadrilateral.every(a=>a.raw===8&&a.consistent===0),"quadrilateral census");
console.log(JSON.stringify({pentagon,quadrilateral}));
