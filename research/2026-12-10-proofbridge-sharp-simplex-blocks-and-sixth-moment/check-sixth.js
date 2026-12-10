"use strict";
const Q4=[9n,-48n,46n,48n,9n],R2=[1n,0n,1n];
const choose=[[-2n,3,1],[3n,2,2],[2n,1,3]];
function fall(n,k){let c=1n;for(let m=0;m<k;m++)c*=BigInt(n-m);return c;}
function D(P){let n=P.length-1;return Array.from({length:n-3},(_,j)=>choose.reduce((s,[c,a,b])=>s+c*fall(n-j-b,a)*fall(j+b,b)*(P[j+b]||0n),0n));}
function shift(Q,j,len){return Array.from({length:len},(_,i)=>Q[i-j]||0n);}
const cols=[0,1,2].map(i=>D(shift(Q4,i,7)).join()).join(";");
if(cols!=="10800,1632,-1080;-2880,14184,2880;-1080,-1632,10800"||D(Q4)[0]!==1704n)throw Error("Differential coefficients changed");
const trace=[0,1,2].map(i=>D(shift(R2,i,5)).join()).join(",");
if(trace!=="12,0,12")throw Error("Radial trace changed");
const a=11880n,b=-5760n,c=1632n,d=14184n,base=9720n;
const p=a*a+c*c-base*base,q=b*b+d*d-base*base,r=a*b+c*d,det=p*q-r*r;
if(p!==49319424n||q!==139885056n||r!==-45280512n||det!==4848725621145600n||p<=0n||det<=0n)throw Error("Positive multiplier changed");
console.log(JSON.stringify({homogeneousDerivativeColumns:cols,quarticDerivative:1704,radialTrace:trace,positiveDefinitePrincipalMinors:[p.toString(),det.toString()]}));
