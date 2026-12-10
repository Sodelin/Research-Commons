'use strict';
const A=require('node:assert/strict');
const F=[[-4,2],[-3,-1],[-2,-4],[-1,3],[1,-3],[2,4],[3,1],[4,-2]],G=[[-4,1],[-3,-2],[-2,3],[-1,-4],[1,4],[2,-3],[3,2],[4,-1]];
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const groups=new Map(), lengths={};
for(const [x,y] of F) for(const [X,Y]of G) {
 let a=x-X,b=y-Y; const g=gcd(a,b); A(g>0);
 a/=g; b/=g; if(a<0||(a===0&&b<0)){a=-a;b=-b;}
 const id=[a,b].join(',');if(!groups.has(id))groups.set(id,{a,b,p:[]});
 groups.get(id).p.push([g,-b*x+a*y]);
}
A.equal(groups.size,20);
let old=0;
for(const {a,b,p}of groups.values()){
 const k=a*a+b*b; lengths[k]=(lengths[k]??0)+1;
 A.equal(new Set(p.map(z=>z[1])).size,p.length);
 const ms=p.map(z=>z[0]).sort((x,y)=>x-y);
 if(k===1||k===5){A.deepEqual(ms,[1,1,1,1,...Array(4).fill(k===1?7:3)]);old++;}
 else A.deepEqual(ms,[1,1]);
}
A.equal(old,4);
A.deepEqual(lengths,{1:2,5:2,13:2,17:4,29:4,41:2,61:2,73:2});
console.log(JSON.stringify({crossPairs:64,directions:20,lengths,old}));
