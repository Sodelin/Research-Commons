'use strict';
const assert=require('node:assert/strict');
const NV=9,NC=8,UP=2,DOWN=3,PP=0,MM=1;
function* perms(n,bag,p=[]){
 if(p.length===n){yield p.slice();return;}
 for(let i=0;i<bag.length;i++)if(bag[i]){
  bag[i]--;p.push(i);yield*perms(n,bag,p);p.pop();bag[i]++;
 }
}
function* positions(q,N=NV,k=0,P=Array.from({length:NV},()=>Array(7).fill(0))){
 if(k===q.length){yield P;return;}
 function* rec(n,i){
  if(i===N-1){P[i][k]=n;yield*positions(q,N,k+1,P);P[i][k]=0;return;}
  for(let a=0;a<=n;a++){P[i][k]=a;yield*rec(n-a,i+1);}
  P[i][k]=0;
 }
 yield*rec(q[k],0);
}
function* arrangements(){
 const essential=NV-1,disk=NV-1;
 for(let b=0;b<=essential;b++){
  const path=Array.from({length:essential-1},(_,i)=>[i,i+1]);
  if(b>0)yield {b,E:[...path,[b-1,disk]]};
  if(b<essential)yield {b,E:[...path,[disk,b]]};
  if(b>0&&b<essential)yield {b,E:[...path.filter((_,i)=>i!==b-1),[b-1,disk],[disk,b]]};
 }
}
function describe(E,word,P){
 const V=Array.from({length:NV},(_,i)=>({i,ports:[],M:P[i].slice(),degree:i===NV-1?0:1,need:new Set()}));
 for(let i=0;i<NC;i++){
  const [a,b]=E[i],t=word[i];
  V[a].ports.push({ep:b,id:i,t,h:0});V[b].ports.push({ep:a,id:i,t,h:1});
 }
 let sum=0;
 for(const v of V){
  const p=v.ports, [pa,ma,pt,mt,m0,p1,nd]=v.M, marks=pa+ma+pt+mt+m0+p1+nd;
  const pp=p.filter(x=>x.t===PP).length,mm=p.filter(x=>x.t===MM).length,
   up=p.filter(x=>x.t===UP).length,dn=p.filter(x=>x.t===DOWN).length;
  const orig=v.degree+mm+ma+mt-pa-pt-pp+nd; if(orig<0)return null;sum+=orig;
  // Discard no essential by its vertical count: this screen is gap independent.
  if(!v.degree&&ma+pt-pa-mt+p1+up-dn<0)return null;
  if(!v.degree&&!marks&&!up&&(dn||mm!==1||orig+pp!==1))return null;
  if(v.degree&&up&&!(ma||m0||pt||p1))return null;
  const out=p.filter(x=>x.t===MM&&!x.h).length,inc=mm-out;
  if(v.degree&&out&&!inc&&!up&&!dn&&(!marks||marks===1&&pt))return null;
  v.orig=orig;
  // Exterior and rigid RR-down components force -T on an essential lower partner.
  if(v.degree&&!marks&&!mm&&!up){
   if(!dn){
    if(pp!==1||!p[0].h)return null;
    v.rigid=p[0];
   } else if(dn===1&&pp===1&&p.length===2){
    const pp0=p.find(x=>x.t===PP),dd=p.find(x=>x.t===DOWN);
    if(pp0.h&&!dd.h)v.rigid=pp0;
   }
  }
  v.cnt=orig+marks+p.length;
 }
 assert.equal(sum,NV-1+P.reduce((r,x)=>r+x[6],0));
 for(const v of V)if(v.rigid&&V[v.rigid.ep].degree){
  const b=V[v.rigid.ep];if(!b.M[3])return null;b.need.add(v.rigid.id);
 }
 return V;
}
const result=[],survivors=[];
for(const ca of [4,5])for(const ct of [4,5]){
 const no=9-ca-ct;if(no<0)continue;
 const a=2*ca-NC,t=2*ct-NC;
 for(let c0=0;c0<=no;c0++)for(let c1=0;c1<=no-c0;c1++){
  const cd=no-c0-c1,h=[ca,ct,c0,c1,cd].join('');let raw=0,kept=0;
  for(let alpha=0;alpha<=a;alpha++)for(let tau=0;tau<=t;tau++)for(let u=0;u<=NC;u++){
   const p=ct-tau-u,n=NC-ca+alpha-u,d=u+ca-ct+tau-alpha;
   if(Math.min(p,n,d)<0)continue;
   const bc=[p,n,u,d],nM=[alpha,a-alpha,tau,t-tau,c0,c1,cd];
   if(u&&u+1>1+nM[1]+nM[2]+nM[4]+nM[5])continue;
   const placements=Array.from(positions(nM),P=>P.map(q=>q.slice()));
   let graphs=0;
   for(const {b,E} of arrangements()){
    graphs++;
    for(const word of perms(NC,bc.slice()))for(const P of placements){
     raw++;
     const V=describe(E,word,P);if(!V)continue;
     kept++;
     assert.deepEqual([h,alpha,tau,u],['45000',0,1,1]);
     const lo=V[5],middle=V[6],high=V[7];
     assert(lo.degree===1&&middle.degree===1&&high.degree===1);
     assert.deepEqual(middle.M,[0,0,0,1,0,0,0]);assert.equal(middle.orig,0);
     assert.deepEqual(middle.ports.map(q=>[q.ep,q.id,q.t,q.h]),[[5,5,PP,1],[7,6,PP,0]]);
     assert.deepEqual(high.M,[0,0,0,0,0,0,0]);assert.equal(high.orig,0);
     assert.deepEqual(high.ports.map(q=>[q.ep,q.id,q.t,q.h]),[[6,6,PP,1]]);
     assert.deepEqual([...middle.need],[6]);
     survivors.push({b,word,positiveT:P.findIndex(x=>x[2])});
    }
   }
   assert.equal(graphs,23);
  }
  result.push([h,raw,kept]);
 }
}
assert.deepEqual(result,[['44001',14490,0],['44010',246330,0],['44100',246330,0],['45000',5984370,6],['54000',5984370,0]]);
assert.deepEqual(survivors.map(x=>[x.b,x.positiveT]),[[2,2],[3,2],[3,3],[4,3],[4,4],[5,4]]);
console.log(JSON.stringify({result,survivors}));
