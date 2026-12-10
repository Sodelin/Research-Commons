'use strict';
const assert=require('node:assert/strict');
let tests=0,drops=0;
for(let n=1;n<=8;n++)for(let mask=0;mask<2**n;mask++){
 const s=Array.from({length:n},(_,i)=>mask&(1<<i)?1:-1);
 const S=s.reduce((a,v,i)=>a+(i%2?-v:v),0);
 for(let k=0;k<=n;k++){
  let L=0;
  for(let take=0;take<2**n;take++){
   let agree=0,disagree=0,sgn=1;
   for(let i=0;i<n;i++)if(take&(1<<i)){
    if(s[i]===sgn)agree++;else disagree++;sgn=-sgn;
   }
   if(agree<=k&&disagree<=k)L=Math.max(L,agree+disagree);
  }
  const formula=n>=2*k+1?2*k:Math.abs(S)<=2*k-n?n:n-1;
  assert.equal(L,formula);tests++;if(L<Math.min(n,2*k))drops++;
 }
}
console.log(JSON.stringify({tests,drops}));
