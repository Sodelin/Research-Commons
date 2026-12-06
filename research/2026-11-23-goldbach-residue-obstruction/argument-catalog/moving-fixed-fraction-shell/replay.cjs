"use strict";
function gcd(a,b){return b?gcd(b,a%b):a;}
const ph=Array.from({length:500},(_,n)=>n);
for(let p=2;p<ph.length;p++)if(ph[p]===p)for(let k=p;k<ph.length;k+=p)ph[k]=ph[k]/p*(p-1);
function mu(n){let e=0;for(let p=2;p*p<=n;p++)if(n%p===0){n/=p;e++;if(n%p===0)return 0;}if(n>1)e++;return e&1?-1:1;}
const ok=(b,e)=>{if(!b)throw Error(e)};
let trials=0,actualTerms=0,plateauTerms=0,models=0;
for(let N=80;N<=486;N+=2)for(const A of [5,9,12])for(const b of [2,3,4])for(const Y of [N>>1,N-1]){
 const K=[];for(let k=1;k*A<N;k++)if(b*A*k>N)K.push(k);
 const actual1=[],actual2=[], model1=[],model2=[];
 for(const k of K)if(gcd(k,N)===1)for(let n=1;n<=Y&&n<N-A*k;n++){
  if((N-n)%k===0){
   const j=(N-n)/k;actual1.push([k,j,n,mu(N-n)*mu(k)].join(","));
   if(j>2*A)plateauTerms++;
  }
  model1.push(n+":"+k+":"+mu(k)+":"+ph[k]);
 }
 for(let j=A+1;j<b*A;j++)for(let n=1;n<=Y&&b*A*n<b*A*N-j*N;n++)if((N-n)%j===0){
  const k=(N-n)/j;if(gcd(k,N)===1)actual2.push([k,j,n,mu(j)*mu(k)**2*Number(gcd(j,k)===1)].join(","));
 }
 for(let n=1;n<=Y;n++)for(let k=1;A*k<N-n;k++)if(b*A*k>N&&gcd(k,N)===1)model2.push(n+":"+k+":"+mu(k)+":"+ph[k]);
 ok(JSON.stringify(actual1.sort())===JSON.stringify(actual2.sort()),"actual moving support/coefficient");
 ok(JSON.stringify(model1.sort())===JSON.stringify(model2.sort()),"strict model swap");
 actualTerms+=actual1.length;models+=model1.length;trials++;
}
console.log(JSON.stringify({trials,actualTerms,plateauTerms,models}));
