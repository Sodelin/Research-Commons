function gcd(a,b){return b?gcd(b,a%b):a;}
function sample(d,t,x){
  const g=gcd(d,t),q=d/g,H=(t-2*d)/g;
  if(!(q>=2&&H>=1))throw Error("invalid inputs");
  const A=[];
  if(x>=0)for(let j=0;j<x;j++)A.push([2*d,d]);
  else for(let j=0;j<-x-1;j++)A.push([d,0]);
  A.push([t,2*d]);
  if(x>=0){for(let j=0;j<H+1;j++)A.push([d,2*d]);for(let j=0;j<x;j++)A.push([0,d]);}
  else for(let j=0;j<H-x+1;j++)A.push([d,2*d]);
  for(let j=0;j<q-2;j++)A.push([t,2*d]);
  A.push([t,x>=0?d:0]);
  return [A,[x,H-2*x,x-q-H,q]];
}
function verify(d,t,A,expected){
  let r=0;const rows=new Set,cols=new Set;const vals=[0,d,2*d,t],p=Array(4).fill(0);
  for(const [a,b] of A){
    if(a===b||rows.has(r)||cols.has(r+a)||!vals.includes(a)||!vals.includes(b))throw Error("invalid edge");
    rows.add(r);cols.add(r+a);p[vals.indexOf(a)]++;p[vals.indexOf(b)]--;r+=a-b;
  }
  if(r||String(p)!==String(expected))throw Error("profile");
}
let n=0;
for(let d=2;d<=25;d++)for(let t=2*d+1;t<=4*d+12;t++)if(t%d!==0)for(let x=-10;x<=10;x++){
  const [A,p]=sample(d,t,x);verify(d,t,A,p);verify(d,t,A.slice().reverse().map(([a,b])=>[b,a]),p.map(v=>-v));n+=2;
}
console.log(n+" simple cycles verified");
