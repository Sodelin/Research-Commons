'use strict';
const assert=require('node:assert/strict');
// Walk the cycle from row 0 with a t1 negative occurrence on the first step.
function bruteTwo(m,t1,t2,cap=100000000){
 const P=new Map([[0,2*m],[3,m]]),Q=new Map([[1,3*m]]);
 for(const t of [t1,t2]){P.set(t,(P.get(t)||0)+1);Q.set(t,(Q.get(t)||0)+1);}
 const plus=[...P],minus=[...Q],N=3*m+2;
 const L=Math.max(2,Math.abs(t1-1),Math.abs(t2-1)),mid=2*L*(N+2);
 const rowbits=new Uint8Array(2*mid+1),colbits=new Uint8Array(2*mid+1),path=[];
 const cross=new Uint16Array(2*mid+1), lim=Math.abs(t1-1)+Math.abs(t2-1)-m-1;
 let e=0;
 // Increment or undo the contribution max(ceil(X_cut/2)-1,0).
 function edge(a,b,inc){for(let j=Math.min(a,b);j<Math.max(a,b);j++){
    const n=cross[j+mid];
    if(inc>0){if(n>=2&&!(n&1))e++;}else if(n>=3&&(n&1))e--;
    cross[j+mid]=n+inc;
 }}
 let visits=0,aborted=false;
 function go(i,r){
  if(++visits>cap){aborted=true;return false;}
  if(i===N)return r===0;
  if(rowbits[r+mid])return false;
  rowbits[r+mid]=1;
  for(const pa of plus)if(pa[1]>0){
   const a=pa[0],c=r+a;
   if(colbits[c+mid])continue;
   edge(r,c-1,1);
   if(e>lim){edge(r,c-1,-1);continue;}
   colbits[c+mid]=1;pa[1]--;
   for(const qb of minus)if(qb[1]>0&&(i>0||qb[0]===t1)){
    const b=qb[0],next=c-b;
    if(i===N-1?next!==0:rowbits[next+mid])continue;
    edge(c-1,next,1);
    if(e<=lim){
     qb[1]--;path.push([a,b]);
     if(go(i+1,next))return true;
     path.pop();qb[1]++;
    }
    edge(c-1,next,-1);
    if(aborted)break;
   }
   pa[1]++;colbits[c+mid]=0;edge(r,c-1,-1);
   if(aborted)break;
  }
  rowbits[r+mid]=0;return false;
 }
 const yes=go(0,0);
 return {yes,visits,aborted,word:yes?path.slice():null};
}
// Run only the requested radii, within the checked small-array range.
const radii = process.argv.length>2 ? process.argv.slice(2).map(Number) : [8,9];
assert(radii.every(R=>Number.isInteger(R)&&8<=R&&R<=20));
assert.equal(new Set(radii).size,radii.length);
for (const R of radii) {
 const F=Math.floor((2*R-1)/3), census=[];
 let cases=0,visits=0;
 for(let m=2*F;m<=2*R-3;m++){
  let count=0,total=0;
  for(let t=1-R;t<=1+R;t++)for(let u=t;u<=1+R;u++){
   if(Math.abs(t-1)+Math.abs(u-1)<m+1)continue;
   const result=bruteTwo(m,t,u);
   assert(!result.aborted,JSON.stringify({R,m,t,u,visits:result.visits}));
   assert(!result.yes,JSON.stringify({R,m,t,u,witness:result.word}));
   count++; total+=result.visits;
  }
  cases+=count;visits+=total;census.push([m,count,total]);
 }
 console.log(JSON.stringify({R,cases,visits,census}));
}
