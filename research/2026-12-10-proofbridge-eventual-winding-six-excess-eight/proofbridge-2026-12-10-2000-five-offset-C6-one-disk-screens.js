'use strict';
const assert=require('node:assert/strict');
const T={
 'PA':[1,0,0,1], 'MA':[-1,0,1,0], 'PT':[1,2,0,1], 'MT':[-1,-2,1,0],
 'PD':[1,1,0,1], 'MD':[-1,-1,1,0], 'UR':[0,1,0,0], 'UC':[0,1,1,1],
 'DR':[0,-1,0,0], 'DC':[0,-1,1,1], 'P0':[0,0,0,1], 'M1':[0,-1,1,0]
};
const marks=['PA','MA','PT','MT'],left=['PD','MD','UR','DC'],right=['PD','MD','UC','DR'];
const cfg=[
 ['A',0,0,0],['A',0,0,1],['A',1,0,0],['A',1,0,1],
 ['T',0,1,0],['T',0,1,1],['T',0,2,0],['T',0,2,1]];
const key=(i,j,p)=>[i,j,p].join(',');
const cache=new Map();
function solve(E,M,orig,ord){
 const things=[];
 for(const [side,type] of E.entries())if(type>=0)things.push({tag:side===0?'L':'R',name:(side===0?left:right)[type],n:1});
 for(const [i,n] of M.entries())if(n)things.push({tag:'',name:marks[i],n});
 if(orig)things.push({tag:'',name:'PD',n:orig});
 if(ord){things.push({tag:'',name:'P0',n:ord});things.push({tag:'',name:'M1',n:ord});}
 const cacheKey=things.map(x=>x.tag+x.name+x.n).join(',');
 if(cache.has(cacheKey))return cache.get(cacheKey);
 const len=things.reduce((n,x)=>n+x.n,0),p0=T[things[0].name][2],on=new Set([key(0,0,p0)]),src=[],w=[];
 assert(len>=2&&len<=16);
 let count=0,maxj=0,maxi=0;
 function go(h,i,j,p,depth){
  const [u,v,q,t]=T[things[h].name];assert(p===q);
  w.push(h);
  const I=i+u,J=j+v,K=key(I,J,t);
  if(depth===len){
   if(I===0&&J===0&&t===p0){
    const xx=src.map(z=>z[0]),yy=src.map(z=>z[1]);
    const wi=Math.max(...xx)-Math.min(...xx),wj=Math.max(...yy)-Math.min(...yy);
    assert(wi<=4&&wj<=5);
    maxi=Math.max(maxi,wi);maxj=Math.max(maxj,wj);count++;
   }
  }else if(!on.has(K)){
   on.add(K);src.push([I,J,t]);
   for(let k=0;k<things.length;k++)if(things[k].n&&T[things[k].name][2]===t){
    things[k].n--;go(k,I,J,t,depth+1);things[k].n++;
   }
   src.pop();on.delete(K);
  }
  w.pop();
 }
 things[0].n--;src.push([0,0,p0]);go(0,0,0,p0,1);src.pop();things[0].n++;
 const r={count,maxi,maxj,len};cache.set(cacheKey,r);return r;
}
const out=[];
for(const [w,alpha,tau,u] of cfg){
 const A=+(w==='A'),S=1-A,p=3+S-tau-u,n=3-A+alpha-u,d=u+A-S+tau-alpha,
 avail=[p,n,u,d],tot=[alpha,2*A-alpha,tau,2*S-tau];
 let candidates=0,viable=0,cycles=0,maxi=0,maxj=0,maxLen=0;
 for(let L=-1;L<4;L++)for(let R=-1;R<4;R++){
  if(L<0&&R<0)continue;
  if(avail.some((n,k)=>n<+(L===k)+ +(R===k)))continue;
  for(let pa=0;pa<=tot[0];pa++)for(let ma=0;ma<=tot[1];ma++)for(let pt=0;pt<=tot[2];pt++)for(let mt=0;mt<=tot[3];mt++){
   const pp=+(L===0)+ +(R===0),nn=+(L===1)+ +(R===1),uu=+(L===2)+ +(R===2),dd=+(L===3)+ +(R===3);
   const orig=nn+ma+mt-pa-pt-pp,ord=ma+pt-pa-mt+uu-dd;
   if(orig<0||ord<0)continue;candidates++;
   const res=solve([L,R],[pa,ma,pt,mt],orig,ord);
   if(res.count){viable++;cycles+=res.count;maxLen=Math.max(maxLen,res.len);maxi=Math.max(maxi,res.maxi);maxj=Math.max(maxj,res.maxj);}
  }
 }
 out.push({w,alpha,tau,u,candidates,viable,cycles,maxLen,maxi,maxj});
}

assert.deepEqual(out.map(r=>[r.candidates,r.viable,r.cycles,r.maxLen,r.maxi,r.maxj]),[[32,20,36,10,2,2],[52,42,112,13,3,3],[17,6,8,4,1,1],[45,30,40,9,2,2],[13,6,8,4,1,2],[35,24,30,7,2,3],[11,8,10,4,1,2],[19,16,18,7,1,3]]);
assert.equal(cache.size,93);
console.log(JSON.stringify({cases:out,cache:cache.size}));

