'use strict';
const assert=require('node:assert/strict');
const A=Number(process.env.GAP??36),DD=A+1,TT=A+2, NE=10, Z=Number(process.env.DISKS??1), NV=NE+Z, NC=11;
assert(A>=2&&Number.isInteger(Z)&&[0,2].includes(Z));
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
function* arrangements(){
 const essential=NV-1,disk=NV-1;
 const path=Array.from({length:essential-1},(_,i)=>[i,i+1]);
 function* tree(b,B){
  assert.equal(B.length,8);
  for(let i=0;i<B.length;i++)for(let j=i;j<B.length;j++)
   yield {shape:'tree',b,i,j,E:[...B,B[i],B[j]],omit:[]};
 }
 for(let b=0;b<=essential;b++){
  if(b>0)yield*tree(b,[...path,[b-1,disk]]);
  if(b<essential)yield*tree(b,[...path,[disk,b]]);
  if(b>0&&b<essential){
   const sides=[[b-1,disk],[disk,b]];
   yield*tree(b,[...path.filter((_,i)=>i!==b-1),...sides]);
   const B=[...path,...sides];
   for(let i=0;i<B.length;i++)yield {shape:'triangle',b,i,j:-1,E:[...B,B[i]],omit:[b-1,b]};
  }
 }
}
function* upsets(groups,u,g=0,used=[]){
 if(u===0){yield used.slice();return;}
 if(g===groups.length)return;
 yield*upsets(groups,u,g+1,used);
 const a=groups[g];
 if(u>=2)for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){
  used.push(a[i],a[j]);yield*upsets(groups,u-2,g+1,used);used.pop();used.pop();
 }
 if(u>=3&&a.length===3){
  used.push(...a);yield*upsets(groups,u-3,g+1,used);used.splice(-3);
 }
}
function describe(E,word,P){
 const V=Array.from({length:NV},(_,i)=>({i,ports:[],M:P[i].slice(),degree:i>=NE?0:1,need:new Set()}));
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
 assert.equal(sum,NE);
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
 return true;
}
function supported(a,b,c,shift=0){
 const [o,z]=b;
 if(o.name!=='UR'&&o.name!=='UC')return true;
 const before=[o.name,o.name==='UR'?'MA':'PT'],after=[o.name,o.name==='UR'?'PT':'MA'];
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
  if((v.degree||v.ports.length>1)&&path.length>=3&&!supported(...path.slice(-3))){path.pop();return;}
  if(accept&&k>1){const c=anchors(path);if(!c||!accept({...c,mask,span})){path.pop();return;}}
  let r=z+q.d,b=bit(r);if(!b){path.pop();return;}
  if(k===1){
   if(r-n===p0&&allow(q,typ[first],n)&&
       (!v.degree&&v.ports.length===1||supported(path.at(-2)??path[0],path.at(-1),path[0])&&supported(path.at(-1),path[0],path[1]??path[0]))){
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
function index(Q,bundle){
 const e=bundle[0];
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
  
  for(const k of bundle.slice(1)){const p=b.g[k];assert(p!==null);add('q'+k+':'+(p-z));}
  for(let k=0;k<b.g.length;k++)if(!bundle.includes(k)&&b.g[k]!==null)add('p'+(b.g[k]-z));
 }
 return [ff,full];
}
function query(index,a,bundle){
 const e=bundle[0],[ff,full]=index,p=[],req=[],z=a.g[e];if(z===null)return true;
 for(const k of bundle.slice(1))if(a.g[k]!==null){
  const r=ff.get('q'+k+':'+(a.g[k]-z));if(!r)return false;req.push(r);
 }
 function add(k){const r=ff.get(k);if(r)p.push(r);}
 features(a.mask,-a.span-2*z,add);
 for(const x of a.aa){add('t'+(x-z));add('p'+(x-z));}
 for(const x of a.tt){add('a'+(x-z));add('p'+(x-z));}
 for(let k=0;k<a.g.length;k++)if(a.g[k]!==null){
  const x=a.g[k]-z;add('a'+x);add('t'+x);if(!bundle.includes(k))add('p'+x);
 }
 stats.queries++;
 for(let i=0;i<full.length;i++){
  let x=full[i];for(const v of req)x&=v[i];for(const v of p){x&=~v[i];if(!x)break;}
  if(x)return true;
 }
 return false;
}
function test(V,omit){
 const pivot=V.slice().sort((x,y)=>y.cnt-x.cnt||x.i-y.i)[0].i;
 function rec(i,par=null){
  const v=V[i],ch=[],seen=new Set();
  for(const e of v.ports)if(e.ep!==par&&!seen.has(e.ep)&&!omit.has(pairKey(i,e.ep))){
   seen.add(e.ep);
   const bundle=v.ports.filter(f=>f.ep===e.ep).map(f=>f.id).sort((a,b)=>a-b);
   const x=rec(e.ep,i);
   if(!x.incomplete&&!x.shapes.length)return x;
   ch.push([bundle,x]);
  }
  if(ch.some(([,x])=>x.incomplete))return {incomplete:true,shapes:[]};
  ch.sort((a,b)=>a[0][0]-b[0][0]);
  const key=encode(v)+'|'+ch.map(([e,x])=>e+'@'+x.key.length+'#'+x.key).join(':');let r=cache.get(key);
  const stop=i===pivot;
  if(!r){
   stats.cacheMiss++;
   ch.sort((a,b)=>a[1].shapes.length-b[1].shapes.length);
   const all=ch.map(([e,x])=>[e,index(x.shapes,e)]);
   r=shape(v,all.length?x=>all.every(([e,j])=>query(j,x,e)):null,all[0]?.[0][0]??null,stop);
   r.key=key;
   if(!stop||!r.shapes.length)putCache(key,r);
  }
  return r;
 }
 const r=rec(pivot);return r.incomplete?1:r.shapes.length?2:0;
}



function pairKey(i,j){return Math.min(i,j)*NV+Math.max(i,j);}
function* bands(j=0,old=0,B=[]){
 if(j===Z){yield B.slice();return;}
 for(let b=old;b<=NE;b++){B.push(b);yield*bands(j+1,b,B);B.pop();}
}
function* widths(k,remain,W=[]){
 if(k===0){if(remain===0)yield W.slice();return;}
 for(let j=0;j<=remain;j++){W.push(1+j);yield*widths(k-1,remain-j,W);W.pop();}
}
function* graphBase(){
 const path=Array.from({length:NE-1},(_,i)=>[i,i+1]);
 for(const b of bands()){
  const fixed=path.filter((_,i)=>!b.includes(i+1)), opt=path.filter((_,i)=>b.includes(i+1));
  for(const [j,v] of b.entries()){
   if(v>0)opt.push([v-1,NE+j]);
   if(v<NE)opt.push([NE+j,v]);
  }
  if(Z===2&&b[0]===b[1])opt.push([NE,NE+1]);
  for(let code=0;code<1<<opt.length;code++){
   const E=[...fixed,...opt.filter((_,j)=>code>>j&1)];
   if(E.length<NV-1||E.length>NC)continue;
   const pa=Array.from({length:NV},(_,i)=>i),omit=new Set();
   function find(x){while(x!==pa[x])x=pa[x];return x;}
   for(const [a,b] of E){
    const i=find(a),j=find(b);if(i===j)omit.add(pairKey(a,b));else pa[i]=j;
   }
   if(omit.size!==E.length-NV+1)continue;
   for(const W of widths(E.length,NC-E.length))yield {E,W,omit,b};
  }
 }
}

function* labels(W,leaf,bag,i=0,seq=[]){
 if(i===W.length){if(bag.every(x=>!x))yield seq.slice();return;}
 const m=W[i];
 for(let u=0;u<=Math.min(m,bag[2]);u++){
  if(u===1&&leaf[i]===null)continue;
  for(let p=0;p<=Math.min(bag[0],m-u);p++)for(let n=0;n<=Math.min(bag[1],m-u-p);n++){
   const d=m-u-p-n;if(d>bag[3])continue;
   const q=[p,n,u,d];for(let k=0;k<4;k++)for(let j=0;j<q[k];j++)seq.push(k);
   for(let k=0;k<4;k++)bag[k]-=q[k];yield*labels(W,leaf,bag,i+1,seq);for(let k=0;k<4;k++)bag[k]+=q[k];
   seq.length-=m;
  }
 }
}

function* labelsTree(E,leaf,bag,word=[],i=0,cnt=null,rem=null,needed=0,forbid=0){
 if(cnt===null){
  assert(E.length===NV-1);
  cnt=Array.from({length:NV},()=>Array(6).fill(0));rem=Array(NV).fill(0);
  for(const [x,y] of E){rem[x]++;rem[y]++;}
 }
 if(i===E.length){if(bag.every(x=>x===0))yield word.slice();return;}
 const [a,b]=E[i];rem[a]--;rem[b]--;
 function extra(v,mask){
  if(rem[v]>0)return mask;
  const [p,n,u,d,inc,hi]=cnt[v], w=v<NE?1:0;
  if(p>w+n+2)return -1;  // even two unmatched negative jumps cannot repair horizontal degree.
  if(!w&&!u&&(d||n!==1)||w&&!u&&!d&&(n?inc===0:p!==1||hi!==1)||p>w+n)mask|=1<<v;
  return mask;
 }
 for(let t=0;t<4;t++)if(bag[t]&&(t!==UP||leaf[i]!==null)){
  const N=needed|(t===UP?1<<leaf[i][1]:0), F=forbid|(t===UP?1<<leaf[i][0]:0);
  if(N&F)continue;
  bag[t]--;cnt[a][t]++;cnt[b][t]++;if(t===MM)cnt[b][4]++;if(t===PP)cnt[b][5]++;
  word.push(t);
  let D=extra(a,N);if(D>=0)D=extra(b,D);
  if(D>=0&&!(D&F)){
   const c=D&(D-1);if(!c||!(c&(c-1)))yield*labelsTree(E,leaf,bag,word,i+1,cnt,rem,D,F);
  }
  word.pop();bag[t]++;cnt[a][t]--;cnt[b][t]--;if(t===MM)cnt[b][4]--;if(t===PP)cnt[b][5]--;
 }
 rem[a]++;rem[b]++;
}

const localMemo=new Map();
function fast(V){
 for(const v of V){
  const k=[v.degree,v.orig,v.M.join(','),v.ports.map(p=>[p.t,p.h,+v.need.has(p.id)].join(',')).sort().join(';')].join('/');
  if(!localMemo.has(k)){
   const out=shape(v,null,null,true);
   localMemo.set(k,out.incomplete||out.shapes.length>0);
  }
  if(!localMemo.get(k))return false;
 }
 return true;
}
const results=[];
for(let alpha=0;alpha<=1;alpha++)for(let tau=0;tau<=1;tau++)for(let u=1;u<=2*(2-Z)+Z;u++){
 const d=u+tau-alpha,p=6-tau-u,n=5+alpha-u;
 if(Math.min(d,p,n)<0)continue;
 let total=0,admissible=0,rejected=0,incomplete=0,possible=0,rawTop=0,words=0;
 const pos=[];
 for(let a=0;a<NV;a++)for(let t=0;t<NV;t++){
  const P=Array.from({length:NV},()=>Array(7).fill(0));P[a][1-alpha]++;P[t][3-tau]++;
  const X=1<<a|1<<t,Y=(!alpha?1<<a:0)|(tau?1<<t:0),S=(1<<a)|(!tau?1<<t:0);
  pos.push([P,X,Y,S]);
 }
 for(const {E,W,omit,b} of graphBase()){
  rawTop++;
  const E0=E.flatMap((pq,i)=>Array.from({length:W[i]},()=>pq));
  const dd=[];for(let i=0;i<E0.length;i++)if(E0[i].every(j=>j>=NE))dd.push(i);
  const orientations=Array.from({length:1<<dd.length},(_,mask)=>E0.map((pq,i)=>dd.includes(i)&&mask>>dd.indexOf(i)&1?pq.slice().reverse():pq));
  const Dg=Array(NV).fill(0);for(const [a,b] of E0){Dg[a]++;Dg[b]++;}
  const leaf=E.map(([a,b],i)=>W[i]===1&&(a>=NE&&Dg[a]===1||b>=NE&&Dg[b]===1)?a>=NE&&Dg[a]===1?[a,b]:[b,a]:null);
  for(const F of orientations)for(const word of Z===2?labelsTree(F,leaf,[p,n,u,d]):labels(W,leaf,[p,n,u,d])){
   let j=0,avoid=0,must=0;const ports=Array.from({length:NV},()=>[0,0,0,0,0,0,0]);words++;
   for(let k=0;k<W.length;k++){
    for(let l=0;l<W[k];l++,j++){
     const [a,b]=F[j],t=word[j];ports[a][t]++;ports[b][t]++;if(t===MM)ports[b][4]++;if(t===PP)ports[b][5]++;ports[a][6]++;ports[b][6]++;
     if(t===UP&&leaf[k]!==null){avoid|=1<<leaf[k][0];must|=1<<leaf[k][1];}
    }
   }
   let X0=0,Y0=must,S0=0;
   for(let v=0;v<NE;v++){
    const [pp,mm,U,D,inc,upper]=ports[v];
    if(!U&&!D){
     if(mm&&!inc)S0|=1<<v;
     if(!mm&&(pp!==1||!upper))X0|=1<<v;
    }
   }
   for(const [P,X,Y,S] of pos){
    if((X&avoid)||(X&X0)!==X0||(Y&Y0)!==Y0||(S&S0)!==S0)continue;
    total++;const V=describe(F,word,P);if(!V)continue;admissible++;
    const r=fast(V)?test(V,omit):0;
    if(r===0)rejected++;
    else if(r===1){incomplete++;if(incomplete<=5)console.error('incomplete',JSON.stringify({Z,b,F,word,P}));}
    else{possible++;if(possible<=8)console.error('possible',JSON.stringify({Z,b,F,word,P}));}
   }
  }
 }
 const o={alpha,tau,u,rawTop,words,total,admissible,rejected,incomplete,possible};console.error(JSON.stringify(o));results.push(o);
}
const expected={
 0:[0,10782,3540,41370,0,20160,3180,30135,0,1255,1088,38740,0,3916,1230,40470],
 2:[0,0,0,0,0,0,0,0]
};
assert.deepEqual(results.map(x=>x.admissible),expected[Z]);
assert(results.every(x=>x.rejected===x.admissible&&x.incomplete===0&&x.possible===0));
assert(results.every(x=>x.rawTop===(Z===0?45:529)));
if(Z===2)assert.deepEqual(results.map(x=>x.total),[0,720,110597,59780,0,0,3120,4905]);
console.log(JSON.stringify({A,Z,results,stats}));
