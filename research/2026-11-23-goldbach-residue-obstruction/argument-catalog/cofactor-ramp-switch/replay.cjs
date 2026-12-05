'use strict';
const assert=require('node:assert/strict');
const gc=(a,b)=>b?gc(b,a%b):a;
function mob(n){let a=1;for(let p=2;p*p<=n;p++)if(n%p===0){n/=p;a=-a;if(n%p===0)return 0;}return n>1?-a:a;}
const lcm=(a,b)=>a*b/gc(a,b);
const Aweight=(A,j)=>Math.max(0,Math.min(A,j-A));
let cases=0,nonzero=0;
for(let N=120;N<=260;N+=2)for(const A of [5,8,11])for(const Y of [Math.floor(N/3),Math.floor(2*N/3),N-1]){
 const val=n=>(n*n+5*n+7)%23-11, g=j=>(j%9+2)*Aweight(A,j);
 let old=0,switched=0,moduli=0;
 for(let n=1;n<=Y;n++)for(let k=1;k<=N-n;k++)if((N-n)%k===0){
  const j=(N-n)/k;if(j>A&&j<=2*A)old+=mob(N-n)*mob(k)*val(n)*g(j);
 }
 for(let j=A+1;j<=2*A;j++){
  for(let k=1;k*j<N;k++){
   const n=N-j*k;if(n<=Y)switched+=mob(j)*mob(k)**2*Number(gc(j,k)===1)*val(n)*g(j);
  }
  for(let d=1;d*d*j<N;d++)for(let e=1;e<=j;e++)if(j%e===0){
   const q=j*lcm(d*d,e);
   for(let n=N-q;n>0;n-=q)if(n<=Y)moduli+=mob(j)*mob(d)*mob(e)*val(n)*g(j);
  }
 }
 assert.equal(old,switched);assert.equal(switched,moduli);cases++;nonzero+=old!==0;
}
console.log(JSON.stringify({cases,nonzero}));
