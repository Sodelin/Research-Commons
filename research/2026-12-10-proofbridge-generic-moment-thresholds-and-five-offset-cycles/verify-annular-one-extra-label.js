'use strict';
const assert=require('node:assert/strict');
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
const ceil=(a,b)=>-floor(-a,b);
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
function result(k,q,sign){
 const g=gcd(k,q);
 return sign>0?(k>-q?k+2n*q-g-1n:-k+g-3n):(k>=q?k+g-1n:-k+2n*q-g-1n);
}
function floorCount(k,q,sign){
 const den=10n*q+10n,scale=den*q,B=k*den+1n,F=q*(den-1n);
 let n=q-1n;
 for(let j=0n;j<q;j++){
  const x=B*j+(sign<0?F:0n), y=B*(j+1n)+(sign>0?F:0n);
  n+=max(0n,ceil(max(x,y),scale)-floor(min(x,y),scale)-1n);
 }
 return n;
}
const orient=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
const crosses=(a,b,c,d)=>orient(a,b,c)*orient(a,b,d)<0n&&orient(c,d,a)*orient(c,d,b)<0n;
function direct(k,q,sign){
 const den=10n*q+10n, l=sign>0?q:-q,A=[-1n,0n],B=[k*den,l];
 let n=0n;
 for(let s=min(0n,k)-2n;s<=max(0n,k)+2n;s++)
  for(let h=min(0n,l)-1n;h<=max(0n,l)+1n;h++){
   const row=[s*den-1n,h];
   for(const col of [[s*den,h],[(s-1n)*den,h],[(s-1n)*den,h+1n]])
    if(crosses(A,B,row,col))n++;
  }
 return n;
}
let floorCases=0,segmentCases=0;
for(let q=1n;q<=30n;q++)for(let k=-80n;k<=80n;k++)for(const sign of [-1,1]){
 if(sign>0&&q===1n&&k===-1n)continue;
 const n=result(k,q,sign);
 assert.equal(n,floorCount(k,q,sign));floorCases++;
 if(q<=8n&&-12n<=k&&k<=12n){assert.equal(n,direct(k,q,sign));segmentCases++;}
}
console.log(JSON.stringify({floorCases,segmentCases}));
