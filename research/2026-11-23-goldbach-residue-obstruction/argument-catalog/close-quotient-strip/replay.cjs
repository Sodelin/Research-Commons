"use strict";
const p=[11,13,17,19,23,29],ell=[2,3,5,7,11,13,17,19,29,31,37],g=(a,b)=>b?g(b,a%b):a;
let local=0,tr=0;
for(const q of p)for(let N=100;N<330;N+=2)if(g(N,35*q)===1)for(const l of ell){
 const m=35*q;let V=[];
 for(let t=0;t<l;t++)if(t===0||(N-m*t)%l===0)V.push(t);
 if(V.length!==((N*m)%l===0?1:2))throw Error('wrong local sieve dimension');
 local++;
 for(let s=-l;s<=l;s++)for(const D of [13,27,78]){
 let n=0;for(let x=s;x<s+D;x++)if(V.includes((x%l+l)%l))n++;
 if(Math.abs(l*n-D*V.length)>l*V.length)throw Error('translated interval count');tr++;
 }
}
console.log(JSON.stringify({local,translatedIntervals:tr}));
