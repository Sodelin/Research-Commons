'use strict';
const assert=require('node:assert/strict');
const gcd=(a,b)=>b?gcd(b,a%b):a;
const add=(w,a,b,n)=>{assert(n>=0);for(let i=0;i<n;i++)w.push([a,b]);};
function literal(a,b,m,w,ca,cT){
 const D=a+b,T=a+2*b,R=new Set(),C=new Set(),P=new Map(),M=new Map();
 let x=0;
 for(const [p,q] of w){
  const y=x+p; assert(!R.has(x)&&!C.has(y),JSON.stringify({a,b,m,x,y}));
  R.add(x);C.add(y);P.set(p,(P.get(p)||0)+1);M.set(q,(M.get(q)||0)+1); x=y-q;
 }
 assert.equal(x,0);assert.equal(w.length,D*m+ca+cT);
 for(const [t,h] of [[0,a*m],[a,0],[b,-D*m],[D,b*m],[T,0]])
  assert.equal((P.get(t)||0)-(M.get(t)||0),h);
 for(const [t,c] of [[a,ca],[T,cT]]){assert.equal(P.get(t),c);assert.equal(M.get(t),c);}
}
function two(a,b){
 const D=a+b,T=a+2*b,w=[];
 if(a===1&&b===2)return [[D,a],[D,b],[D,b],[0,T],[a,b],[0,b],[D,b],[T,b]];
 if(a===1){
  w.push([D,a]);add(w,D,b,2);add(w,0,b,2);add(w,D,b,b-3);
  w.push([a,b],[D,T]);add(w,D,b,b-1);w.push([T,b]);return w;
 }
 assert.equal(a,2);
 w.push([0,a]);add(w,0,b,2);add(w,D,b,b-1);w.push([T,b],[D,b],[a,b]);
 add(w,D,b,b);w.push([0,T]);return w;
}
function three(a,b){
 const D=a+b,T=a+2*b,w=[[0,a]];
 add(w,0,b,a);add(w,D,b,b-1);w.push([D,a]);add(w,D,b,2);w.push([a,b]);
 add(w,0,b,a-2);add(w,D,b,b-1);w.push([T,b],[D,b]);add(w,0,b,a);
 add(w,D,b,b-2);w.push([a,b],[0,T]);return w;
}
let windingTwo=0,windingThree=0;
for(let a=1;a<=2;a++)for(let b=2;b<=240;b++)if(a!==b&&gcd(a,b)===1){
 literal(a,b,2,two(a,b),1,1);windingTwo++;
}
for(let a=3;a<=52;a++)for(let b=2;b<=54;b++)if(a!==b&&gcd(a,b)===1){
 literal(a,b,3,three(a,b),2,1);windingThree++;
}
console.log(JSON.stringify({windingTwo,windingThree}));
