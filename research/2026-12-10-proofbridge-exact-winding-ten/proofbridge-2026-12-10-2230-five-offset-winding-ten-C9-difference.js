'use strict';
const assert=require('node:assert/strict');
const A=Number(process.env.GAP??40),DD=A+1,TT=A+2, NV=10, NC=9;
assert(A>=2);
const UP=2,DOWN=3, PP=0,MM=1;
const stats={records:0,admissible:0,visit:0,sigs:0,complete:0,incomplete:0,maxShapes:0,queries:0,cacheMiss:0};
const visitCap=3000000,storeCap=450000,cacheCap=310000;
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
function* arrangements(){yield {b:0,E:Array.from({length:NV-1},(_,i)=>[i,i+1])};}
function describe(E,word,P){
 const V=Array.from({length:NV},(_,i)=>({i,ports:[],M:P[i].slice(),degree:1,need:new Set()}));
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
  if(!v.degree)assert.equal(ordinary,ma+pt-pa-mt+p1+up-dn);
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
 assert.equal(sum,NV+P.reduce((r,x)=>r+x[6],0));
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
function portAnchor(q,z){
 const pre=q.name==='PD'||q.name==='PR'?q.h:q.name==='MD'?DD:q.name==='MU'?TT:q.name==='DR'?1:q.name==='DC'?TT:q.name==='UC'?DD:0;
 return (z+q.p)/2-pre;
}
function banMate(q,z,bit){
 const g=portAnchor(q,z),r0=2*g,r1=r0+2,c0=2*(g+DD)-1,c1=c0+2;
 if(q.name==='UR'||q.name==='DR')return bit(c0)|bit(c1);
 if(q.name==='UC'||q.name==='DC')return bit(r0)|bit(r1);
 const upper=q.name==='MU'||((q.name==='PD'||q.name==='PR')&&q.h===1);
 return upper?(bit(r0)|bit(c0)):(bit(r1)|bit(c1));
}
function analytic2PP(v,typ,first,span,bit,accept,stop){
 if(process.env.ANALYTIC==='0'||!v.degree||v.orig||v.need.size||
    v.M[1]!==1||v.M.some((x,i)=>i!==1&&x!==0)||v.ports.length!==2||
    !v.ports.every(p=>p.t===PP)||v.ports[0].h===v.ports[1].h)return null;
 const lo=typ.find(q=>q.tag>=0&&!q.h),hi=typ.find(q=>q.tag>=0&&q.h),sh=typ[first].h?0:-A;
 assert.equal(span,4*A+4);const shapes=[];
 for(let k=2;k<A;k++){
  stats.visit++;
  let mask=0n;
  const set=(l,r,p)=>{for(let x=l;x<=r;x++)mask|=bit(2*(x+sh)-p);};
  set(0,k,0);set(A,A,0);set(A+k,2*A,0);
  set(1,k,1);set(A+k,2*A,1);set(A+1,A+1,1);set(2*A+1,2*A+1,1);
  const g=Array(NC).fill(null);g[lo.tag]=A+sh;g[hi.tag]=-1+sh;
  const obj={g,aa:[k+sh-1],tt:[],span,mask};
  if(!accept||accept(obj)){shapes.push(obj);if(stop)break;}
 }
 stats.sigs++;stats.complete++;stats.maxShapes=Math.max(stats.maxShapes,shapes.length);
 return {shapes,incomplete:false};
}
function anchors(path){
 const g=Array(NC).fill(null),aa=[],tt=[];
 for(const [q,z] of path){
  const x=(z+q.p)/2;
  if(q.tag>=0){
   g[q.tag]=portAnchor(q,z);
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
 const local=analytic2PP(v,typ,first,span,bit,accept,stop);if(local)return local;
 const path=[],groups=new Map();let visits=0,found=false,incomplete=false,count=0;
 function go(q,z,mask,n,k,ban){
  if(found||incomplete)return;
  if(q.tag>=0){const f=banMate(q,z,bit);if(mask&f)return;ban|=f;}
  if(++visits>visitCap){incomplete=true;return;}
  path.push([q,z]);
  if((v.degree||v.ports.length>1)&&path.length>=3&&!supported(...path.slice(-3))){path.pop();return;}
  if(accept&&k>1){const c=anchors(path);if(!c||!accept({...c,mask,span})){path.pop();return;}}
  let r=z+q.d,b=bit(r);if(!b){path.pop();return;}
  if(k===1){
   if(r-n===p0&&allow(q,typ[first],n)&&
       (!v.degree&&v.ports.length===1||supported(path.at(-2)??path[0],path.at(-1),path[0])&&supported(path.at(-1),path[0],path[1]??path[0]))){
    let m=mask,good=true;
    for(let j=0;j<n;j++){const b=bit(r-j);if(!b||((m|ban)&b)){good=false;break;}m|=b;}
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
  if((mask|ban)&b){path.pop();return;}mask|=b;
  const max=Math.min(n,q.name==='MU'?1:q.name==='PR'?0:n);
  for(let g=0;g<=max;g++){
   if(g){r--;b=bit(r);if(!b||((mask|ban)&b))break;mask|=b;}
   for(const p of typ)if(p.n&&p.p===(r&1)&&allow(q,p,g)){
    p.n--;go(p,r,mask,n-g,k-1,ban);p.n++;
    if(found||incomplete)break;
   }
   if(found||incomplete)break;
  }
  path.pop();
 }
 typ[first].n--;go(typ[first],p0,bit(p0),n0,k0,0n);typ[first].n++;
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
function needs(E,word){
 const P=Array.from({length:NV},()=>[0,0,0,0,0,0,0]);
 for(let k=0;k<NC;k++){
  const [a,b]=E[k],t=word[k];
  P[a][t]++;P[b][t]++;if(t===MM)P[b][4]++;if(t===PP)P[b][5]++;
  P[a][6]++;P[b][6]++;
 }
 let any=0,elig=0,strong=0,neg=0;
 for(let v=0;v<NV;v++){
  const [pp,mm,u,d,inMM,highPP,deg]=P[v];
  if(pp>mm+1)neg|=1<<v;
  
  if(u)elig|=1<<v;
  if(!u&&!d){
   if(mm&&!inMM)strong|=1<<v;
   if(!mm&&(pp!==1||!highPP))any|=1<<v;
  }
 }
 return [any,elig,strong,neg];
}
function masks(P){
 let any=0,elig=0,strong=0,neg=0;
 for(let v=0;v<NV;v++){
  const [pa,ma,pt,mt,m0,p1,nd]=P[v];
  if(ma||mt||nd)neg|=1<<v;
  if(pa||ma||pt||mt||m0||p1||nd)any|=1<<v;
  if(ma||pt||m0||p1)elig|=1<<v;
  if(pa||ma||mt||m0||p1||nd)strong|=1<<v;
 }
 return [any,elig,strong,neg,P];
}
if(process.env.VERIFY_CHART==='1'){
 const v={degree:1,orig:0,M:[0,1,0,0,0,0,0],need:new Set(),ports:[{id:0,h:1,t:PP,ep:0},{id:1,h:0,t:PP,ep:2}]};
 const key=r=>r.shapes.map(q=>[q.g,q.aa,q.tt,q.span,q.mask.toString()].join('|')).sort();
 for(const from of [0,1]){
  delete process.env.ANALYTIC;const x=shape(v,null,from,false);
  process.env.ANALYTIC='0';const y=shape(v,null,from,false);
  assert(!x.incomplete&&!y.incomplete);assert.deepEqual(key(x),key(y));assert.equal(x.shapes.length,A-2);
 }
 console.log(JSON.stringify({A,verifiedBothRotations:true,shapesPerRotation:A-2}));process.exit(0);
}


const DSTAT={local:0,orders:0,branches:0,cap:0,yes:0,no:0};
let chartsCapped=[];
function differenceLocal(v,wantWord=false){
 DSTAT.local++;
 const typ=atoms(v), n=typ.reduce((s,o)=>s+o.n,0), first=typ.findIndex(o=>o.tag>=0);
 assert(first>=0);
 const I=1e8, lim=Number(process.env.DCAP??70000);
 let count=0, solved=null, capped=false;
 const P=[];
 function order(){
  DSTAT.orders++;if(++count>lim){capped=true;return;}
  let D=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0:I));
  // Matrix coefficient bounds Y_i-Y_j; parity is inserted by the API on Z_i.
  function add(D,i,j,c){
   const w=Math.floor((c+P[i].p-P[j].p)/2);
   if(w>=D[i][j])return D;
   if(w+D[j][i]<0)return null;
   const O=D.map(r=>r.slice());
   for(let a=0;a<n;a++)if(D[a][i]<I)for(let b=0;b<n;b++)if(D[j][b]<I)
    O[a][b]=Math.min(O[a][b],D[a][i]+w+D[j][b]);
   return O;
  }
  function at(i,off=0){return [i,off];}
  function le(D,[i,a],[j,b],delta=0){return add(D,i,j,delta+b-a);}
  function eq(D,u,o){D=le(D,u,o);return D&&le(D,o,u);}
  const lo=[],hi=[],F=[],anchors0=[],aa0=[],tt0=[];
  for(let i=0;i<n;i++){
   const j=(i+1)%n,o=P[i],q=P[j];
   lo.push(at(j));hi.push(at(i,o.d));
   // PR can only leave immediately for MT; MU permits at most one decrement.
   if(o.name==='PR'){
    if(q.name!=='MT')return;
    D=eq(D,lo[i],hi[i]);
   }else if(o.name==='MU'){
    D=le(D,lo[i],hi[i],allow(o,q,0)?0:-1);
    if(D)D=le(D,hi[i],lo[i],1);
   }else D=le(D,lo[i],hi[i],allow(o,q,0)?0:-1);
   if(!D)return;
   if(o.tag>=0){
    const pre=o.name==='PD'||o.name==='PR'?o.h:o.name==='MD'?DD:o.name==='MU'?TT:o.name==='DR'?1:o.name==='DC'?TT:o.name==='UC'?DD:0;
    const h=o.p-2*pre;anchors0.push(at(i,h));
    const r0=h,c0=h+2*DD-1;
    if(o.name==='UR'||o.name==='DR')F.push(at(i,c0),at(i,c0+2));
    else if(o.name==='UC'||o.name==='DC')F.push(at(i,r0),at(i,r0+2));
    else{
     const upper=o.name==='MU'||((o.name==='PD'||o.name==='PR')&&o.h===1);
     F.push(at(i,r0+2*!upper),at(i,c0+2*!upper));
    }
   }else if(o.name==='PA'||o.name==='MA')aa0.push(at(i,o.p-2*(o.name==='PA'?1:A+1)));
   else if(o.name==='PT'||o.name==='MT')tt0.push(at(i,o.p-2*(o.name==='PT'?0:TT)));
  }
  // Every listed pair of rows/columns or crossing anchors must be separated.
  const dis=[];
  for(let i=0;i<anchors0.length;i++){
   for(let j=0;j<i;j++)dis.push([anchors0[i],anchors0[j]]);
   for(const q of aa0)dis.push([anchors0[i],q]);
   for(const q of tt0)dis.push([anchors0[i],q]);
  }
  for(const p of aa0)for(const q of tt0)dis.push([p,q]);
  const sup=[];
  for(let i=0;i<n;i++){
   const k=(i+n-1)%n,j=(i+1)%n,o=P[i];
   if(o.name!=='UR'&&o.name!=='UC')continue;
   const before=o.name==='UR'?['MA','M0']:['PT','P1'],after=o.name==='UR'?['PT','P1']:['MA','M0'];
   const Q=[];
   if(before.includes(P[k].name))Q.push([hi[k],at(i)]);
   if(after.includes(P[j].name))Q.push([hi[i],at(j)]);
   if(!Q.length)return;
   sup.push(Q);
  }
  function fit(D){
   DSTAT.branches++;if(++count>lim){capped=true;return;}
   const z=D.map((R,i)=>2*Math.min(...R)-P[i].p),g=([i,o])=>z[i]+o;
   // On any violation branch on its exhaustive two-way separating comparison.
   function split(u,w,p,q){
    const E=le(D,u,w,-1);if(E)fit(E);
    if(solved||capped)return;
    const F=le(D,p,q,-1);if(F)fit(F);
   }
   for(let i=0;i<n;i++)for(let j=0;j<i;j++)
    if(g(lo[i])<=g(hi[j])&&g(lo[j])<=g(hi[i])){
     split(hi[i],lo[j],hi[j],lo[i]);return;
    }
   for(const f of F)for(let i=0;i<n;i++)if(g(lo[i])<=g(f)&&g(f)<=g(hi[i])){
    split(f,lo[i],hi[i],f);return;
   }
   for(const [p,q] of dis)if(g(p)===g(q)){split(p,q,q,p);return;}
   solved=wantWord?P.map((o,i)=>[o.tag,o.name,o.d,z[i]-z[0]+P[0].p]):true;
  }
  function supRec(D,i){
   if(i===sup.length){fit(D);return;}
   for(const [a,b] of sup[i]){
    const E=eq(D,a,b);if(E)supRec(E,i+1);
    if(solved||capped)return;
   }
  }
  supRec(D,0);
 }
 function go(){
  if(P.length===n){order();return;}
  for(const o of typ)if(o.n){
   if(P.at(-1)?.name==='PR'&&o.name!=='MT')continue;
   o.n--;P.push(o);go();P.pop();o.n++;
   if(solved||capped)return;
  }
 }
 typ[first].n--;P.push(typ[first]);go();P.pop();typ[first].n++;
 if(solved)DSTAT.yes++;
 else if(capped){DSTAT.cap++;chartsCapped.push(v.key);}
 else DSTAT.no++;
 return {solved,capped};
}

const B=4; // absent boundary port.
function* subv(M,k=0,P=[]){
 if(k===M.length){yield P.slice();return;}
 for(let n=0;n<=M[k];n++){P.push(n);yield*subv(M,k+1,P);P.pop();}
}
const V=new Map(), unary=new Map(), histFilter=process.env.HIST;
function sig(l,r,M,f){
 const key=[l,r,f,...M].join('');
 if(V.has(key))return V.get(key);
 const [pa,ma,pt,mt,m0,p1,nd]=M, marks=M.reduce((a,b)=>a+b,0);
 const n=[0,0,0,0,0];n[l]++;n[r]++;
 const [pp,mm,up,dn]=n;
 const orig=1+mm+ma+mt-pa-pt-pp+nd;
 let valid=orig>=0&&A+orig+pp-mm-nd+p1+2*(pt-mt)+up-dn>=0;
 valid=valid&&(!f||r===PP&&mt>0);
 valid=valid&&(!up||ma||pt||m0||p1);
 if(r===MM&&l!==MM&&!up&&!dn&&(!marks||marks===1&&pt))valid=false;
 let rigid=false;
 if(!marks&&!mm&&!up){
  if(!dn){if(pp!==1||l!==PP)valid=false;else rigid=true;}
  else if(l===PP&&r===DOWN)rigid=true;
 }
 if(!valid){V.set(key,null);return null;}
 const ports=[];
 if(l!==B)ports.push({t:l,h:1,id:0,ep:0});
 if(r!==B)ports.push({t:r,h:0,id:1,ep:1});
 const v={degree:1,l,r,rigid,f,orig,ports,M,need:new Set(f?[1]:[]),key,cnt:orig+marks+ports.length};
 V.set(key,v);return v;
}
function exists(v){
 if(!unary.has(v.key)){
  const z=differenceLocal(v);
  
  if(process.env.VERIFY==='1'){
   const n0=atoms(v).reduce((s,o)=>s+o.n*o.d,0);const old=n0<0?{incomplete:false,shapes:[]}:shape(v,null,null,true);
   if(!old.incomplete&&!z.capped)assert.equal(!!z.solved,!!old.shapes.length,JSON.stringify({A,key:v.key,v}));
  }
  unary.set(v.key,z.capped||!!z.solved);
 }
 return unary.get(v.key);
}
function solve(C,M,submit){
 const memo=new Map(), sub=new Map();
 function rec(i,l,f,c,m){
  let mm=m.join(''),k=i+'|'+l+f+'|'+c.join('')+'|'+mm;
  if(memo.has(k))return memo.get(k);
  let T=0;
  if(!sub.has(mm))sub.set(mm,[...subv(m)]);
  const choices=i===NV-1?[B]:[0,1,2,3].filter(j=>c[j]>0);
  for(const r of choices){
   if(r!==B)c[r]--;
   for(const M of sub.get(mm)){
    // On the last vertex all unallocated marks reside here.
    if(r===B&&M.some((x,j)=>x!==m[j]))continue;
    for(let f1=0;f1<=(r===PP&&M[3]?1:0);f1++){
     const v=sig(l,r,M,f1);if(!v||+v.rigid!==f||!exists(v))continue;
     T+=r===B?1:rec(i+1,r,f1,c,m.map((x,j)=>x-M[j]));
    }
   }
   if(r!==B)c[r]++;
  }
  memo.set(k,T);return T;
 }
 const possible=rec(0,B,0,C,M);
 if(possible&&submit&&process.env.VERIFY!=='1'){
  const track=[];
  function emit(i,l,f,c,m){
   if(!rec(i,l,f,c,m))return;
   const choices=i===NV-1?[B]:[0,1,2,3].filter(j=>c[j]>0);
   for(const r of choices){
    if(r!==B)c[r]--;
    for(const M of sub.get(m.join(''))){
     if(r===B&&M.some((x,j)=>x!==m[j]))continue;
     for(let f1=0;f1<=(r===PP&&M[3]?1:0);f1++){
      const v=sig(l,r,M,f1);if(!v||+v.rigid!==f||!exists(v))continue;
      track.push(v);
      if(r===B)submit(track);else emit(i+1,r,f1,c,m.map((x,j)=>x-M[j]));
      track.pop();
     }
    }
    if(r!==B)c[r]++;
   }
  }
  emit(0,B,0,C,M);
 }
 return [possible,memo.size];
}
const out=[];
for(const ca of [5,6,7])for(const ct of [5,6,7]){
 const e=12-ca-ct;if(e<0)continue;
 const a=2*ca-NC,t=2*ct-NC;
 for(let c0=0;c0<=e;c0++)for(let c1=0;c1<=e-c0;c1++){
  const cd=e-c0-c1,h=[ca,ct,c0,c1,cd].join('');
  if(histFilter&&histFilter!==h)continue;
  let cnt=0,mem=0,tuples=0,live=[],checks=0,neg=0,cap=0,yes=0;
  for(let alpha=0;alpha<=a;alpha++)for(let tau=0;tau<=t;tau++)for(let u=0;u<=NC;u++){
   const p=ct-tau-u,n=NC-ca+alpha-u,d=u+ca-ct+tau-alpha;
   if(Math.min(p,n,d)<0)continue;
   const C=[p,n,u,d],M=[alpha,a-alpha,tau,t-tau,c0,c1,cd];
   if(u&&u+1>M[1]+M[2]+M[4]+M[5])continue;
   
   const [y,k]=solve(C,M,track=>{
    const E=arrangements().next().value.E, word=track.slice(0,-1).map(v=>v.r), P=track.map(v=>v.M);
    const V=describe(E,word,P);assert(V);
    checks++;
    const ans=test(V);
    if(ans===0)neg++;
    else if(ans===1){cap++;if(cap<=5)console.error('terminal-cap',JSON.stringify({A,h,alpha,tau,u,word,P}));}
    else {yes++;if(yes<=8)console.error('possible',JSON.stringify({A,h,alpha,tau,u,word,P}));}
   });
   cnt+=y;mem+=k;tuples++;if(y)live.push([alpha,tau,u,y]);
  }
  if(process.env.VERIFY!=='1')assert.equal(checks,cnt);const q={h,cnt,mem,tuples,live,charts:unary.size,checks,neg,cap,yes};console.error(JSON.stringify(q));out.push(q);
 }
}
const expected={'65001':120,'66000':3502,'75000':7604};
if(process.env.VERIFY!=='1'){
 if(histFilter===undefined)assert.equal(out.length,15);
 for(const row of out){const e=expected[row.h]??0;assert.equal(row.checks,e);assert.equal(row.neg,e);assert.equal(row.cap,0);assert.equal(row.yes,0);}
 assert.equal(stats.incomplete,0);
}
console.log(JSON.stringify({A,out,DSTAT,chartsCapped,stats}));
