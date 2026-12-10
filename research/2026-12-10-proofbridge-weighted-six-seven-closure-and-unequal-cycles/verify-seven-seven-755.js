"use strict";
// Standalone Node replay; all coefficient arithmetic is exact BigInt.
const menus=[[5,1],[1,5],[-4,1],[-1,4],[4,5],[5,4]];
const permutations=[];
(function perm(p=[],r=[0,1,2,3,4]) {
  if(!r.length){ permutations.push(p); return; }
  for(let i=0;i<r.length;i++) perm([...p,r[i]],r.filter((_,j)=>j!==i));
})();
const charts=[[[0,0],[0,1],[1,0],[1,1],[2,2]]];
for(let i=0;i<2;i++) for(let j=0;j<2;j++) {
  const q=[];
  for(let k=0;k<2;k++) for(let l=0;l<2;l++) if(k!==i||l!==j) q.push([k,l]);
  q.push([i,2],[2,j]); charts.push(q);
}
const vec=(a,b,s=0,r=0)=>[a,b,s,r].map(BigInt);
const add=(a,b,k=1n,l=1n)=>a.map((v,i)=>k*v+l*b[i]);
const sub=(a,b)=>add(a,b,1n,-1n);
const abs=x=>x<0n?-x:x;
function gcd(a,b){ a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a; }
function inject(rows,raw){
  let r=raw.slice();
  for(let j=0;j<4;j++){
    if(!r[j])continue;
    if(!rows[j]){
      let d=0n;for(const x of r)d=gcd(d,x);
      const out=rows.slice();out[j]=r.map(x=>x/d);return out;
    }
    const a=rows[j][j],b=r[j],d=gcd(a,b);
    r=add(r,rows[j],a/d,-b/d);
    let q=0n;for(const x of r)q=gcd(q,x);if(q>1n)r=r.map(x=>x/q);
  }
  return rows;
}
const results=[];
for(const [num,den] of menus){
  const n=BigInt(num),d=BigInt(den);
  // Position vectors in the u,d*v coordinates, as linear forms in A,B,s,r.
  const chart=(sign,k)=>charts[k].map(([i,j])=>[
    [vec(1,sign),vec(-1,-sign),vec(0,0,1)][i],
    [vec(d,BigInt(sign)*n),vec(-d,-BigInt(sign)*n),vec(0,0,0,1)][j]]);
  const heavy=[
    [[vec(1,1),vec(d,n)],[vec(-1,-1),vec(-d,-n)]],
    [[vec(1,-1),vec(d,-n)],[vec(-1,1),vec(-d,n)]],
  ];
  const X=([u,dv])=>add(u,dv,n,-1n); // factor n-d suppressed
  const Y=([u,dv])=>add(u,dv,-d,1n);
  const basic=[vec(1,0),vec(0,1),vec(1,1),vec(1,-1),vec(d,n),vec(d,-n)];
  const singleton=[];
  for(const [u,v] of heavy.flat()){
    singleton.push(sub(u,vec(0,0,1)),sub(v,vec(0,0,0,1)));
  }
  const tally={rank4:0,heavyCollapse:0,singletonCollision:0,fullMatchLevelCollision:0,survive:0};
  for(let i=0;i<5;i++)for(let j=0;j<5;j++){
    const F=chart(-1,i),G=chart(1,j),fx=F.map(X),gx=G.map(X);
    const full=[];
    for(const side of [F.concat(heavy[0]),G.concat(heavy[1])]){
      for(let k=0;k<7;k++)for(let l=0;l<k;l++){
        full.push(sub(X(side[k]),X(side[l])),sub(Y(side[k]),Y(side[l])));
      }
    }
    for(const px of permutations){
      let rows=Array(4);
      for(let k=0;k<5;k++)rows=inject(rows,sub(fx[k],gx[px[k]]));
      if(rows.filter(Boolean).length===4){tally.rank4++;continue;}
      const forced=x=>inject(rows,x)===rows;
      if(basic.some(forced)){tally.heavyCollapse++;continue;}
      if(singleton.some(forced)){tally.singletonCollision++;continue;}
      if(full.some(forced)){tally.fullMatchLevelCollision++;continue;}
      tally.survive++;
    }
  }
  const receipt=Object.values(tally);
  if(JSON.stringify(receipt)!=="[1120,1840,16,24,0]")throw Error(JSON.stringify([num,den,tally]));
  results.push([num,den,tally]);
}
console.log(JSON.stringify(results,null,2));
