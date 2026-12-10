"use strict";
function run(tiedXA) {
  const out=[];
  const c=(a,g)=>tiedXA?[a+g,g,a-g,-2*a-g]:[a,g,g,a-g,-2*a-g];
  const pos=v=>v.reduce((s,w)=>s+Math.max(0,w),0);
  for(const a of [-2,-1,1,2])for(const g of [-2,-1,0,1,2])
    if(pos(c(a,g))<=2 && pos(c(-a,1-g))<=2)out.push([a,g]);
  return out;
}
const counts=[run(false),run(true)];
if(JSON.stringify(counts)!=="[[],[[-1,1],[1,0]]]")throw Error(JSON.stringify(counts));
console.log(JSON.stringify(counts));
