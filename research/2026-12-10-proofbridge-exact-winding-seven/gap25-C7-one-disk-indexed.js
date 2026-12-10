'use strict';
const assert=require('node:assert/strict');
const A=25,DD=A+1,TT=A+2, NV=8, NC=7;
const UP=2,DOWN=3, PP=0,MM=1;
const stats={records:0,admissible:0,visit:0,sigs:0,complete:0,incomplete:0,maxShapes:0,queries:0,cacheMiss:0};
const visitCap=5200000,storeCap=450000,cacheCap=310000;
const T={
 PA:[2*A-1,0,0], MA:[1-2*A,1,0], PT:[2*TT-1,0,0], MT:[1-2*TT,1,0],
 PD:[2*DD-1,0,0], PR:[2*DD-1,0,0],MD:[1-2*DD,1,0], MU:[1-2*DD,1,0],
 UR:[2,0,1], UC:[2,1,1], DR:[-2,0,1], DC:[-2,1,1], M0:[1,1,0], P1:[1,0,0], ND:[1-2*DD,1,0]
};
const tags=['PA','MA','PT','MT','M0','P1','ND'];
const sides=[['PD','MU','UC','DR'],['PD','MD','UR','DC']];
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
  const ordinary=A*v.degree+orig+pp-mm-nd+p1+2*(pt-mt)+up-dn;
  if(ordinary<0)return null;
  if(!v.degree)assert.equal(ordinary,ma+pt-pa-mt+up-dn);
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
function atoms(v){
 const x=[];
 for(const [i,n] of v.M.entries())if(n)x.push({name:tags[i],tag:-1,h:0,n});
 if(v.orig)x.push({name:'PD',tag:-1,h:0,n:v.orig});
 for(const {t,h,id} of v.ports)x.push({name:t===0&&v.need.has(id)?'PR':sides[h][t],tag:id,h,n:1});
 for(const o of x){const [d,p,c]=T[o.name];o.d=d;o.p=p;o.c=c;
 }
 return x;
}
function allow(x,y,g){
 if(x.name==='PR'&&(g||y.name!=='MT'))return false;
 if(x.name==='MU'&&g>1)return false;
 if(!g&&(x.name==='DR'&&!['PA','P1'].includes(y.name)||x.name==='DC'&&!['MT','M0'].includes(y.name)||y.name==='DR'&&!['MT','M0'].includes(x.name)||y.name==='DC'&&!['PA','P1'].includes(x.name)))return false;
 return true;
}
function supported(a,b,c,shift=0){
 const [o,z]=b;
 if(o.name!=='UR'&&o.name!=='UC')return true;
 const before=o.name==='UR'?['MA','M0']:['PT','P1'];
 const after=o.name==='UR'?['PT','P1']:['MA','M0'];
 return a[1]+a[0].d===z&&before.includes(a[0].name)||z+o.d===c[1]+shift&&after.includes(c[0].name);
}
function anchors(path){
 const g=Array(NC).fill(null),aa=[],tt=[];
 for(const [q,z] of path){
  const x=(z+q.p)/2;
  if(q.tag>=0){
   const pre=q.name==='PD'||q.name==='PR'?q.h:q.name==='MD'?DD:q.name==='MU'?TT:q.name==='DR'?1:q.name==='DC'?TT:q.name==='UC'?DD:0;
   g[q.tag]=x-pre;
  }else if(q.name==='PA'||q.name==='MA')aa.push(x-(q.name==='PA'?1:A+1));
  else if(q.name==='PT'||q.name==='MT')tt.push(x-(q.name==='PT'?0:TT));
 }
 if(new Set(g.filter(x=>x!==null)).size!==g.filter(x=>x!==null).length||aa.some(x=>g.includes(x)||tt.includes(x))||tt.some(x=>g.includes(x)))return null;
 aa.sort((a,b)=>a-b);tt.sort((a,b)=>a-b);
 return {g,aa,tt};
}
function encode(v){
 return [v.degree,v.orig,v.M.join(','),v.ports.map(p=>[p.id,p.t,p.h,+v.need.has(p.id)].join(',')).join(';')].join('/');
}
let cache=new Map(),cached=0;
function putCache(key,obj){
 if(obj.shapes.length>cacheCap)return;
 while(cache.size&&cached+obj.shapes.length>cacheCap){
  const k=cache.keys().next().value;cached-=cache.get(k).shapes.length;cache.delete(k);
 }
 cache.set(key,obj);cached+=obj.shapes.length;
}
function shape(v,accept,from,stop){
 const typ=atoms(v);let first=typ.findIndex(o=>o.tag>=0&&(from===null||o.tag===from));assert(first>=0);
 const k0=typ.reduce((s,o)=>s+o.n,0),n0=typ.reduce((s,o)=>s+o.n*o.d,0),span=typ.reduce((s,o)=>s+o.n*Math.max(o.d,0),0)+2,p0=typ[first].p;
 assert(n0>=0);const powers=Array.from({length:2*span+1},(_,i)=>1n<<BigInt(i)),bit=z=>powers[z+span]??0n;
 const path=[],groups=new Map();let visits=0,found=false,incomplete=false,count=0;
 function go(q,z,mask,n,k){
  if(found||incomplete)return;
  if(++visits>visitCap){incomplete=true;return;}
  path.push([q,z]);
  if(v.degree&&path.length>=3&&!supported(...path.slice(-3))){path.pop();return;}
  if(accept&&k>1){const c=anchors(path);if(!c||!accept({...c,mask,span})){path.pop();return;}}
  let r=z+q.d,b=bit(r);if(!b){path.pop();return;}
  if(k===1){
   if(r-n===p0&&allow(q,typ[first],n)&&
       (!v.degree||supported(path.at(-2)??path[0],path.at(-1),path[0])&&supported(path.at(-1),path[0],path[1]??path[0]))){
    let m=mask,good=true;
    for(let j=0;j<n;j++){const b=bit(r-j);if(!b||(m&b)){good=false;break;}m|=b;}
    if(good){
     const c=anchors(path);if(c&&(!accept||accept({...c,mask:m,span}))){
      const k=[c.g.join(','),c.aa.join(','),c.tt.join(',')].join('/');let p=groups.get(k);
      if(!p){p={...c,span,m:new Set()};groups.set(k,p);}
      if(!p.m.has(m)){p.m.add(m);count++;if(count>storeCap)incomplete=true;if(stop)found=true;}
     }
    }
   }
   path.pop();return;
  }
  if(mask&b){path.pop();return;}mask|=b;
  const max=Math.min(n,q.name==='MU'?1:q.name==='PR'?0:n);
  for(let g=0;g<=max;g++){
   if(g){r--;b=bit(r);if(!b||(mask&b))break;mask|=b;}
   for(const p of typ)if(p.n&&p.p===(r&1)&&allow(q,p,g)){
    p.n--;go(p,r,mask,n-g,k-1);p.n++;
    if(found||incomplete)break;
   }
   if(found||incomplete)break;
  }
  path.pop();
 }
 typ[first].n--;go(typ[first],p0,bit(p0),n0,k0);typ[first].n++;
 const shapes=[];for(const p of groups.values())for(const mask of p.m)shapes.push({g:p.g,aa:p.aa,tt:p.tt,span:p.span,mask});
 stats.visit+=visits;stats.sigs++;stats.complete+=!incomplete;stats.incomplete+=incomplete;stats.maxShapes=Math.max(stats.maxShapes,shapes.length);
 return {shapes,incomplete};
}
function features(mask,base,f){
 for(let k=base;mask;k+=32,mask>>=32n){
  let x=Number(mask&0xffffffffn)>>>0;
  while(x){const v=x&-x;f(k+31-Math.clz32(v));x&=x-1;}
 }
}
function index(Q,e){
 const width=Math.ceil(Q.length/32),full=Array(width).fill(-1);
 if(Q.length%32)full[width-1]=(2**(Q.length%32)-1)|0;
 const ff=new Map();
 for(let i=0;i<Q.length;i++){
  const b=Q[i],word=i>>>5,bit=1<<(i&31),z=b.g[e];assert(z!==null);
  function add(k){
   let v=ff.get(k);if(!v){v=new Int32Array(width);ff.set(k,v);}v[word]|=bit;
  }
  features(b.mask,-b.span-2*z,add);
  for(const y of b.aa)add('a'+(y-z));for(const y of b.tt)add('t'+(y-z));
  for(const p of b.g)if(p!==null)add('p'+(p-z));
 }
 return [ff,full];
}
function query(index,a,e){
 const [ff,full]=index,p=[],z=a.g[e];if(z===null)return true;
 function add(k){const r=ff.get(k);if(r)p.push(r);}
 features(a.mask,-a.span-2*z,add);
 for(const x of a.aa){add('t'+(x-z));add('p'+(x-z));}
 for(const x of a.tt){add('a'+(x-z));add('p'+(x-z));}
 for(let k=0;k<a.g.length;k++)if(a.g[k]!==null){
  const x=a.g[k]-z;add('a'+x);add('t'+x);if(k!==e)add('p'+x);
 }
 stats.queries++;
 for(let i=0;i<full.length;i++){
  let x=full[i];for(const v of p){x&=~v[i];if(!x)break;}
  if(x)return true;
 }
 return false;
}
function test(V){
 const pivot=V.slice().sort((x,y)=>y.cnt-x.cnt||x.i-y.i)[0].i;
 function rec(i,par=null){
  const v=V[i],ch=[];
  for(const e of v.ports)if(e.ep!==par){
   const x=rec(e.ep,i);
   if(!x.incomplete&&!x.shapes.length)return x;
   ch.push([e.id,x]);
  }
  if(ch.some(([,x])=>x.incomplete))return {incomplete:true,shapes:[]};
  ch.sort((a,b)=>a[0]-b[0]);
  const key=encode(v)+'|'+ch.map(([e,x])=>e+'@'+x.key.length+'#'+x.key).join(':');let r=cache.get(key);
  const stop=i===pivot;
  if(!r){
   stats.cacheMiss++;
   ch.sort((a,b)=>a[1].shapes.length-b[1].shapes.length);
   const all=ch.map(([e,x])=>[e,index(x.shapes,e)]);
   r=shape(v,all.length?x=>all.every(([e,j])=>query(j,x,e)):null,all[0]?.[0]??null,stop);
   r.key=key;
   if(!stop||!r.shapes.length)putCache(key,r);
  }
  return r;
 }
 const r=rec(pivot);return r.incomplete?1:r.shapes.length?2:0;
}


const results=[];
for(let alpha=0;alpha<=1;alpha++)for(let tau=0;tau<=1;tau++)for(let u=0;u<=2;u++){
 const p=4-tau-u,n=3+alpha-u,d=u+tau-alpha;
 if(Math.min(p,n,d)<0)continue;
 const bc=[p,n,u,d],nM=[alpha,1-alpha,tau,1-tau,0,0,0];
 if(u&&u+1>1+nM[1]+nM[2])continue;
 let total=0,admissible=0,rejected=0,unresolved=0,projected=0,graphs=0;
 for(const {b,E} of arrangements()){
  graphs++;
  for(const word of perms(NC,bc.slice()))for(const P of positions(nM)){
   total++;stats.records++;
   const V=describe(E,word,P);if(!V)continue;
   admissible++;stats.admissible++;
   const r=test(V);
   if(r===0)rejected++;
   else if(r===1){unresolved++;if(unresolved<=5)console.error('cap',JSON.stringify({b,E,alpha,tau,u,word,P}));}
   else {projected++;if(projected<=5)console.error('candidate',JSON.stringify({b,E,alpha,tau,u,word,P}));}
  }
 }
 assert.equal(graphs,20);
 results.push({alpha,tau,u,total,admissible,rejected,unresolved,projected});
 console.error('done',JSON.stringify(results.at(-1)));cache.clear();cached=0;if(global.gc)global.gc();
}
assert.deepEqual(results.map(r=>[r.alpha,r.tau,r.u,r.total,r.admissible,r.rejected,r.unresolved,r.projected]),[
 [0,0,0,44800,0,0,0,0],[0,0,1,537600,8,8,0,0],[0,1,0,179200,0,0,0,0],
 [0,1,1,806400,100,100,0,0],[0,1,2,537600,69,69,0,0],[1,1,0,44800,0,0,0,0],
 [1,1,1,537600,12,12,0,0]
]);
assert.deepEqual(Object.values(stats),[2688000,189,131458,143,143,0,8142,99068,143]);
console.log(JSON.stringify({A,results,stats}));
