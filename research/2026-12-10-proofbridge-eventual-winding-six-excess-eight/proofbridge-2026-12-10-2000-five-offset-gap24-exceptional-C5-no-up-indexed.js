'use strict';
const assert=require('node:assert/strict');
const PA=0,MA=1,PT=2,MT=3,PD=4,MD=5;
function templates(){
 const out=[];
 for(const w of ['A','T']){
  const A=+(w==='A'),T=1-A,ua=1+2*A,ut=1+2*T;
  for(let x=0;x<=ua;x++)for(let y=0;y<=ut;y++)for(let u=0;u<=Math.max(0,(A?ua-x:y)-1);u++){
   const p=3+T-y-u,n=2-A+x-u,d=u+A-T+y-x;
   if(Math.min(p,n,d)<0)continue;
   out.push([w,x,y,u,[p,n,u,d],[x,ua-x,y,ut-y]]);
  }
 }
 return out;
}
// path edges: 0=++,1=--,2=up,3=down; vertices increase with nesting.
function* multisetWords(n,bag,p=[]){
 if(p.length===n){yield p.slice();return;}
 for(let i=0;i<bag.length;i++)if(bag[i]){
  bag[i]--;p.push(i);yield*multisetWords(n,bag,p);p.pop();bag[i]++;
 }
}
function* placements(nMarks,nVerts,k=0,P=Array.from({length:6},()=>[0,0,0,0])){
 if(k===nMarks.length){yield P;return;}
 const r=nMarks[k];
 function* co(n,start){
  if(start===nVerts-1){P[start][k]=n;yield*placements(nMarks,nVerts,k+1,P);P[start][k]=0;return;}
  for(let i=0;i<=n;i++){P[start][k]=i;yield*co(n-i,start+1);}P[start][k]=0;
 }
 yield*co(r,0);
}
function chart(W,E,P,total,checkLocal=false){
 const needMT=new Set();
 let extra=0,M=[],ordinaryD=[];
 for(let v=0;v<6;v++){
  const [ap,am,tp,tm]=P[v],ar=[E[v-1],E[v]],np=+(ar[0]===0)+ +(ar[1]===0),nm=+(ar[0]===1)+ +(ar[1]===1),mx=ar.includes(2)||ar.includes(3),
   ord=1+nm+am+tm-ap-tp-np;
  if(ord<0)return -1;
  extra+=ord;ordinaryD.push(ord);M.push(ap+am+tp+tm);
  // Low vertex of a pure -- subpath: exactly one upper minus-D port.
  if(ar[1]===1&&ar[0]!==1&&!mx){
   if(!M[v]||M[v]===tp)return -2;
   if(!total[MT]&&M[v]===1&&ap===1&&ar[0]===0)return -2;
   if(!total[MT]&&M[v]===2&&ap===1&&tp===1&&ar[0]===0)return -2;
  }
  if(!M[v]&&!nm&&!mx){
   if(v!==5||np!==1)return -3;
  }
 }
 assert.equal(extra,6);
 for(let i=0;i<5;i++)if(E[i]===2){
  // Both arms must use marks of the same eligible larger label.
  const k=W==='A'?MA:PT;if(!P[i][k]||!P[i+1][k])return -4;
 }
 // Exterior-high suffix propagation through blocks retained after
 // all ++ links are cut. No mixed at the lower partner column of ++.
 const roots=[];
 if(!M[5]&&E[4]===0)roots.push(4);
 for(let v=1;v<5;v++)if(!M[v]&&E[v-1]===0&&E[v]===3)roots.push(v-1);
 for(const root of roots){
  let hi=root;
  while(hi>=0){
   if(!P[hi][MT])return -5;
   needMT.add(hi);
   let lo=hi,pure=true;
   while(lo>0&&E[lo-1]!==0){lo--;if(E[lo]!==1)pure=false;}
   let bag=[0,0,0,0];
   for(let x=lo;x<=hi;x++)for(let k=0;k<4;k++)bag[k]+=P[x][k];
   if(!pure||bag[PA]||bag[MA]||bag[MT]!==1)break;
   // This pure block's -T is at its highest vertex. If that
   // is not also the source, source has only positive T or no mark.
   if(lo!==hi)return -5;
   if(bag[PT]){if(lo>0)return -5;break;}
   if(lo===0)break;
   hi=lo-1;
  }
 }
 if(checkLocal) for(let v=0;v<6;v++){
  const atoms=[];
  for(let i=0;i<4;i++)for(let j=0;j<P[v][i];j++)atoms.push(['PA','MA','PT','MT'][i]);
  for(let j=0;j<ordinaryD[v];j++)atoms.push('PD');
  for(const side of [0,1]){
   const k=E[v-1+side];if(k===undefined)continue;
   if(k===0)atoms.push(side&&needMT.has(v)?'PR':'PD');
   else if(k===1)atoms.push(side?'MU':'MD');
   else if(k===2)atoms.push(side?'UC':'UR');
   else atoms.push(side?'DR':'DC');
  }
  if(!local(W,atoms))return -6;
 }
 return literal(E,P,ordinaryD,needMT);
}
const Deltas={
 PA:[2,-1,0],MA:[-2,1,1],PT:[2,3,0],MT:[-2,-3,1],PD:[2,1,0],PR:[2,1,0],
 MD:[-2,-1,1],MU:[-2,-1,1],UR:[0,2,0],UC:[0,2,1],DR:[0,-2,0],DC:[0,-2,1]
};
const memory=new Map();let chartQueries=0,ignoredBig=0,maxH=0;
const allOrders=Array(7);for(let h=1;h<=6;h++)allOrders[h]=[...multisetWords(h,Array(h).fill(1))];
function local(W,atoms){
 const h=atoms.length,types=Object.keys(Deltas),bs=types.map(x=>atoms.filter(y=>x===y).length),key=[W,...bs].join(',');
 if(memory.has(key))return memory.get(key);
 maxH=Math.max(maxH,h);
 if(h>6){ignoredBig++;memory.set(key,true);return true;}
 const first=bs.findIndex(x=>x);assert(first>=0);bs[first]--;
 for(const p of multisetWords(h,bs,[first])){
  const q=p.map(i=>types[i]), mn=Array(h).fill(0),mx=Array(h).fill(Infinity);
  let ok=true;
  for(let j=0;j<h;j++){
   const k=(j+1)%h,i=(j+h-1)%h;
   function before(w){if(q[i]===w)mx[j]=0;else ok=false;}
   function after(w){if(q[k]===w)mx[k]=0;else ok=false;}
   if(q[j]==='UR'){if(W==='A')before('MA');else after('PT');}
   if(q[j]==='UC'){if(W==='A')after('MA');else before('PT');}
   if(q[j]==='PR')after('MT');
   if(q[j]==='MU')mx[k]=Math.min(mx[k],1);
   if(q[j]==='DR'&&q[i]!=='MT'||q[j]==='DC'&&q[i]!=='PA')mn[j]=1;
   if(q[j]==='DR'&&q[k]!=='PA'||q[j]==='DC'&&q[k]!=='MT')mn[k]=1;
  }
  if(!ok||mn.some((x,i)=>x>mx[i]))continue;
  const ds=q.map(x=>Deltas[x]),base=[];
  for(let j=0;j<h;j++){
   const i=(j+h-1)%h,[u,b,r]=ds[i],s=ds[j][2]; 
   base.push([i,j,u/2,Math.floor((b+r-s-mn[j])/2)]);
   if(mx[j]!==Infinity)base.push([j,i,-u/2,Math.floor((mx[j]-b-r+s)/2)]);
  }
  function feasible(E,a){
   const x=Array(h).fill(0);
   for(let v=0;v<h;v++){
    let change=false;
    for(const [i,j,u,b] of E)if(x[j]>x[i]+u*a+b){x[j]=x[i]+u*a+b;change=true;}
    if(!change)return true;
   }
   return false;
  }
  for(const p of allOrders[h]){
   const E=base.slice();
   for(let j=1;j<h;j++){
    const k=p[j-1],l=p[j],i=(k+h-1)%h,[u,b,r]=ds[i];
    E.push([l,i,-u/2,Math.floor((ds[l][2]-r-b-1)/2)]);
   }
   for(const [, , , b] of E)assert(Math.abs(b)<=2);
   chartQueries++;
   if(feasible(E,12)||(h===6&&feasible(E,13))){memory.set(key,true);return true;}
  }
 }
 memory.set(key,false);return false;
}

const A=24,DD=A+1,TT=A+2,shapeCache=new Map(), stats={visit:0,sigs:0,complete:0,incomplete:0,maxShapes:0,pair:0,maxPair:0,sizes:{}};
const scLimit=5500000,pairLimit=20000000,storeLimit=390000,cacheLimit=320000;
let cachedShapes=0;
const LD=['PD','MD','UR','DC'], RD=['PD','MU','UC','DR'];
function at(t,tag){
 const [u,b,p]=Deltas[t];return {t,tag,d:u*A+b,p};
}
function ok(x,y,g){
 if(x.t==='PR'&&(y.t!=='MT'||g!==0))return false;
 if(x.t==='UR'&&(y.t!=='PT'||g!==0)||y.t==='UC'&&(x.t!=='PT'||g!==0))return false;
 if(x.t==='MU'&&g>1)return false;
 if(g===0){
  if(x.t==='DR'&&y.t!=='PA'||x.t==='DC'&&y.t!=='MT')return false;
  if(y.t==='DR'&&x.t!=='MT'||y.t==='DC'&&x.t!=='PA')return false;
 }
 return true;
}
function shape(E,P,ordinary,need,accept=null,from=null,stop=false){
 const typ=[];
 for(let n=0;n<4;n++)if(P[n])typ.push([at(['PA','MA','PT','MT'][n],''),P[n]]);
 if(ordinary)typ.push([at('PD',''),ordinary]);
 for(const [side,c] of E.entries())if(c!==undefined)typ.push([at(side?(c===0&&need?'PR':RD[c]):LD[c],side?'R':'L'),1]);
 const key=typ.map(([q,n])=>q.t+q.tag+n).join(',');
 if(!accept&&shapeCache.has(key))return shapeCache.get(key);
 const atomN=typ.reduce((s,[q,n])=>s+n,0),nOrd=typ.reduce((s,[q,n])=>s+q.d*n,0),
 span=typ.reduce((s,[q,n])=>s+Math.max(q.d,0)*n,0)+2, pow=Array.from({length:2*span+1},(_,i)=>1n<<BigInt(i));
 assert(nOrd>=0&&atomN>=1);
 const firstIndex=typ.findIndex(([q])=>from?q.tag===from:q.tag!==''),first=typ[firstIndex][0],r0=first.p;
 const bit=z=>pow[z+span]??0n;
 const collected=new Map();let visits=0,incomplete=false,count=0,found=false;
 const path=[];
 function go(q,r,mask,n,k,L,R){
  if(found)return;
  if(incomplete||++visits>scLimit){incomplete=true;return;}
  path.push([q,r]);
  if(q.tag==='L')L=r;
  if(q.tag==='R')R=r;
  if(accept&&k>1){
   const h=anchors(path);
   if(!h||!accept({L,R,span,gL:h.L,gR:h.R,aa:h.aa,tt:h.tt,mask})){path.pop();return;}
  }
  let z=r+q.d,b=bit(z);
  if(!b){path.pop();return;}
  if(k===1){
   if(z-n===r0&&ok(q,first,n)){
    let m=mask,good=true;
    for(let i=0;i<n;i++){const p=bit(z-i);if(!p||(m&p)){good=false;break;}m|=p;}
    if(good){


     const h=anchors(path);if(h&&(!accept||accept({L,R,span,gL:h.L,gR:h.R,aa:h.aa,tt:h.tt,mask:m}))){
      const name=[L,R,h.L,h.R,h.aa.join('/'),h.tt.join('/')].join(',');
      let pack=collected.get(name);
      if(!pack){pack={L,R,span,gL:h.L,gR:h.R,aa:h.aa,tt:h.tt,masks:new Set()};collected.set(name,pack);}
      if(!pack.masks.has(m)){pack.masks.add(m);count++;if(stop)found=true;if(count>storeLimit)incomplete=true;}
     }
    }
   }
   path.pop();return;
  }
  if(mask&b){path.pop();return;}mask|=b;
  const end=Math.min(n,q.t==='MU'?1:q.t==='PR'?0:n);
  for(let g=0;g<=end;g++){
   if(g){z--;b=bit(z);if(!b||(mask&b))break;mask|=b;}
   for(const p of typ)if(p[1]&&((z&1)===p[0].p)&&ok(q,p[0],g)){
    p[1]--;go(p[0],z,mask,n-g,k-1,L,R);p[1]++;
    if(incomplete||found)break;
   }
   if(incomplete||found)break;
  }
  path.pop();
 }
 typ[firstIndex][1]--;
 go(first,r0,bit(r0),nOrd,atomN,null,null);
 typ[firstIndex][1]++;
 stats.visit+=visits;stats.sigs++;stats.complete+=!incomplete;stats.incomplete+=incomplete;
 const shapes=[];
 for(const pack of collected.values()) for(const mask of pack.masks)shapes.push({L:pack.L,R:pack.R,span:pack.span,gL:pack.gL,gR:pack.gR,aa:pack.aa,tt:pack.tt,mask});
 stats.maxShapes=Math.max(stats.maxShapes,shapes.length);
 stats.sizes[shapes.length]=(stats.sizes[shapes.length]||0)+1;
 const answer={shapes,incomplete,key};
 if(!accept&&shapes.length<=cacheLimit){
  while(cachedShapes+shapes.length>cacheLimit&&shapeCache.size){
   const q=shapeCache.keys().next().value;cachedShapes-=shapeCache.get(q).shapes.length;shapeCache.delete(q);
  }
  shapeCache.set(key,answer);cachedShapes+=shapes.length;
 }
 return answer;
}

const IH={
 PA:[1,0],MA:[-1,0],PT:[1,2],MT:[-1,-2],PD:[1,1],PR:[1,1],MD:[-1,-1],MU:[-1,-1],
 DR:[0,-1],DC:[0,-1],UR:[0,1],UC:[0,1]
};

function anchors(w){
 let L=null,R=null,aa=[],tt=[];
 for(const [q,z] of w){
  const x=(z+q.p)/2;
  if(q.tag){
   const y=x-(q.t==='PD'||q.t==='PR'?(q.tag==='L'?1:0):q.t==='MD'?DD:q.t==='MU'?TT:q.t==='DR'?1:q.t==='UR'?0:q.t==='UC'?DD:TT);
   if(q.tag==='L')L=y;else R=y;
  }else if(q.t==='PA'||q.t==='MA')aa.push(x-(q.t==='PA'?1:A+1));
  else if(q.t==='PT'||q.t==='MT')tt.push(x-(q.t==='PT'?0:TT));
 }
 if(L!==null&&R!==null&&L===R)return null;
 if(aa.some(x=>x===L||x===R||tt.includes(x))||tt.some(x=>x===L||x===R))return null;
 aa.sort((a,b)=>a-b);tt.sort((a,b)=>a-b);
 return {L,R,aa,tt};
}
function rays(w){
 const out=new Int16Array(A).fill(32767);
 const [f,z0]=w[0];let i=0,j=(z0+f.p)/2,p=f.p;
 function seg(x,y,X,Y){
  if(y===Y)return;
  const lo=Math.min(y,Y),hi=Math.max(y,Y);
  let n=Math.floor((lo-1)/4)+1;
  for(let b=4*n+1;b<hi;b+=4,n++){
   assert(b>lo);
   const v=3*(b-y)*(X-x),d=Y-y;assert.equal(Math.abs(v%d),0);
   const k=((n%A)+A)%A,val=A*(3*x+v/d)+3*b;assert(Math.abs(val)<30000);if(val<out[k])out[k]=val;
  }
 }
 function move(di,dj,t,via){
  const x=4*i-2*p,y=4*j-2*p,X=4*(i+di)-2*t,Y=4*(j+dj)-2*t;
  if(via){seg(x,y,via[0],via[1]);seg(via[0],via[1],X,Y);}else seg(x,y,X,Y);
  i+=di;j+=dj;p=t;
 }
 for(let k=0;k<w.length;k++){
  const [q,z]=w[k],r=w[(k+1)%w.length][1];
  assert.equal(2*(A*i+j)-p,z);
  assert.equal(p,q.p);
  const [di,dj]=IH[q.t];let via;
  if(q.tag){
   const [x,y]=q.t==='PD'||q.t==='PR'?[0,q.tag==='L'?1:0]:q.t==='MD'?[1,1]:q.t==='MU'?[1,2]:q.t==='DR'?[0,1]:q.t==='UR'?[0,0]:q.t==='UC'?[1,1]:[1,2];
   via=[4*(i-x)+1,4*(j-y)+3];
  }
  move(di,dj,q.t==='DR'||q.t==='DC'||q.t==='UR'||q.t==='UC'?p:1-p,via);
  assert.equal(2*(A*i+j)-p,z+q.d);
  for(let n=z+q.d;n>r;n--)if(p)move(0,-1,0);else move(0,0,1);
 }
 assert(i===1&&j===(z0+f.p)/2-A&&p===f.p);
 assert(!out.includes(32767));
 return out;
}
function ordered(s,t,S,T){
 const d=(T-t)/2,m=((d%A)+A)%A;
 return s.rr[0]<S.rr[(A-m)%A]+12*d;
}
const shifts=[2,-2,1-2*DD,2*TT-3];
function physical(E,selected,N=6*DD+7){
 const vals=new Map(),mark=[];
 function put(x,y){assert(!vals.has(x));vals.set(x,y);}
 for(let i=0;i<6;i++){
  const {q,t}=selected[i],L=q.w.length;
  for(let j=0;j<L;j++){
   const [o,r]=q.w[j],x=r+t,y=x+o.d,z=q.w[(j+1)%L][1]+t;
   assert(y>=z);
   put(x,y);
   for(let k=y;k>z;k--)put(k,k-1);
  }
 }
 for(let i=0;i<5;i++){
  const X=selected[i].q.R+selected[i].t,Y=selected[i+1].q.L+selected[i+1].t;
  assert.equal(Y-X,shifts[E[i]]);
  const U=vals.get(X),V=vals.get(Y);
  if(E[i]===0||E[i]===1){vals.set(X,V);vals.set(Y,U);}
  else if(E[i]===3||E[i]===2){vals.set(X,V);vals.set(Y,U);}
  else assert.fail();
 }
 const p=Array(TT+1).fill(0);let rows=0;
 for(const [x,y] of vals){
  assert.notEqual(x&1,y&1);
  const t=(x&1)?(x-y+1)/2:(y-x+1)/2;
  assert([0,1,A,DD,TT].includes(t));
  p[t]+=x&1?-1:1;rows+=1-(x&1);
 }
 assert.equal(rows,N);assert.deepEqual([p[0],p[1],p[A],p[DD],p[TT]],[6*A,-6*DD,0,6,0]);
 const seen=new Set();let start=vals.keys().next().value,x=start;
 while(!seen.has(x)){seen.add(x);assert(vals.has(x));x=vals.get(x);}
 assert(x===start&&seen.size===vals.size&&vals.size===2*N);
 return [...vals];
}
function compatible(a,b,e){
  const t=a.R+shifts[e]-b.L,d=t/2;
  assert.equal(Math.abs(t%2),0);assert.equal(a.gR,b.gL+d);
  if(a.gL!==null&&(a.gL===b.gL+d||b.gR!==null&&a.gL===b.gR+d)||b.gR!==null&&a.gR===b.gR+d)return false;
  if((a.mask<<BigInt(1024-a.span))&(b.mask<<BigInt(1024+t-b.span)))return false;
  if(a.aa.some(x=>x===b.gL+d||b.gR!==null&&x===b.gR+d||b.tt.includes(x-d)))return false;
  if(a.tt.some(x=>x===b.gL+d||b.gR!==null&&x===b.gR+d||b.aa.includes(x-d)))return false;
  if(b.aa.some(x=>x+d===a.gR||a.gL!==null&&x+d===a.gL)||b.tt.some(x=>x+d===a.gR||a.gL!==null&&x+d===a.gL))return false;
  return true;
 }

const suffix=new Map();let sfxShapes=0;
function features(mask,base,f){
 for(let k=base;mask;k+=32,mask>>=32n){
  let x=Number(mask&0xffffffffn)>>>0;
  while(x){const v=x&-x;f(k+31-Math.clz32(v));x&=x-1;}
 }
}
function makeIndex(Q,side){
 const width=Math.ceil(Q.length/32),full=Array(width).fill(-1);
 if(Q.length%32)full[width-1]=(2**(Q.length%32)-1)|0;
 const ff=new Map();
 for(let i=0;i<Q.length;i++){
  const b=Q[i],word=i>>>5,bit=1<<(i&31),z=side==='L'?b.gL:b.gR;
  assert(z!==null);
  function add(k){
   let v=ff.get(k);if(!v){v=new Int32Array(width);ff.set(k,v);}
   v[word]|=bit;
  }
  features(b.mask,-b.span-2*z,add);
  for(const y of b.aa)add('a'+(y-z));for(const y of b.tt)add('t'+(y-z));
  add('p0');const o=side==='L'?b.gR:b.gL;if(o!==null)add('p'+(o-z));
 }
 return [ff,full];
}
function query(index,a,side){
 const [ff,full]=index,p=[];
 const z=side==='L'?a.gL:a.gR, other=side==='L'?a.gR:a.gL;
 if(z===null)return true;
 function add(k){const r=ff.get(k);if(r)p.push(r);}
 features(a.mask,-a.span-2*z,add);
 for(const x of a.aa){add('t'+(x-z));add('p'+(x-z));}
 for(const x of a.tt){add('a'+(x-z));add('p'+(x-z));}
 add('a0');add('t0');
 if(other!==null){const x=other-z;add('a'+x);add('t'+x);add('p'+x);}
 stats.pair++;
 for(let i=0;i<full.length;i++){
  let x=full[i];for(const v of p){x&=~v[i];if(!x)break;}
  if(x)return true;
 }
 return false;
}

function literal(E,P,ordinary,need){
 const enc=i=>[[E[i-1],E[i]],P[i],ordinary[i],need.has(i)],cnt=i=>P[i].reduce((x,y)=>x+y,0)+ordinary[i]+(i===0||i===5?1:2);
 const order=[0,1,2,3,4,5].sort((x,y)=>cnt(y)-cnt(x)),pivot=order[0];
 function gather(step,i){
  let last=null,tail='';
  while(i!==pivot){
   const input=enc(i),k=input.flat().join(',');tail=step+'|'+k+'|'+tail;
   let r=suffix.get(tail);
   if(!r){
    const index=last?makeIndex(last.shapes,step===1?'R':'L'):null,side=step===1?'L':'R';
    r=shape(...input,index?x=>query(index,x,side):null,index?side:null,false);
    if(r.shapes.length<=cacheLimit){
     while(sfxShapes+r.shapes.length>cacheLimit&&suffix.size){
      const k=suffix.keys().next().value;sfxShapes-=suffix.get(k).shapes.length;suffix.delete(k);
     }
     suffix.set(tail,r);sfxShapes+=r.shapes.length;
    }
   }
   if(r.incomplete||!r.shapes.length)return r;
   last=r;i+=step;
  }
  return last;
 }
 const L=gather(1,0),R=gather(-1,5);
 if(L&&!L.incomplete&&!L.shapes.length||R&&!R.incomplete&&!R.shapes.length)return -7;
 if(L?.incomplete||R?.incomplete){
   console.error('tail-cap',JSON.stringify({E,P,pivot,keys:[L?.key,R?.key]}));return -8;
 }
 const a=L?makeIndex(L.shapes,'R'):null,b=R?makeIndex(R.shapes,'L'):null,
 from=!R||L&&L.shapes.length<R.shapes.length?'L':'R',
 accept=x=> (!a||query(a,x,'L'))&&(!b||query(b,x,'R'));
 const r=shape(...enc(pivot),accept,from,true);
 if(r.incomplete){console.error('pivot-cap',JSON.stringify({E,P,pivot,key:r.key}));return -8;}
 if(!r.shapes.length)return -7;
 console.log(JSON.stringify({unverifiedCandidate:true,E,P,pivot,stats}));process.exit(0);
}
function positiveControl(){
 const a=A,D=DD,T=TT,I=[0,1],B=[D,1],J=[0,a],E=[T,1],F=[a,1],L=[0,T],s=null;
 const R=(x,n)=>Array(n).fill(x),Q=R(I,a-3);
 const V=[...Q,J,E,F,I,J,...R(s,a-5),I,I,B,s],Z=[...Q,L,F,...R(s,a-2),B,s],
       W=[...Q,J,B,...R(s,a-2),L,F,...R(s,a-2),E,s,I];
 const rows=[B,I,...V,...Z,...V,...Z,...W,...R(I,a-1)],original=new Map(),cut=new Map(),p=[];
 function put(x,y){assert(!original.has(x));original.set(x,y);}
 for(const [r,z] of rows.entries())if(z){const [x,y]=z;put(2*r,2*(r+x)-1);put(2*(r+y)-1,2*r);}
 assert.equal(original.size,2*(6*DD+8));
 const next=new Map(original);
 const mark=(z,l)=>z?+(z[0]===l)-(z[1]===l):0;
 for(let r=0;r+1<rows.length;r++){
  const t=mark(rows[r],T),a=mark(rows[r+1],A);if(!t||!a)continue;
  const k=t>0?(a>0?0:2):a<0?1:3;
  assert(k!==2);
  const X=k===0?2*r:k===1?2*(r+T)-1:2*(r+1),
        Y=k===0?2*(r+1):k===1?2*(r+D)-1:2*(r+T)-1;
  cut.set(X,at(RD[k],'R'));cut.set(Y,at(LD[k],'L'));p.push([X,Y,k]);
  next.set(X,original.get(Y));next.set(Y,original.get(X));
 }
 assert.equal(p.length,5);
 let all=new Set(),shapes=[];
 for(const r of next.keys()){
  if(all.has(r))continue;
  let x=r,w=[],L=null,R=null,mask=0n,span=512;
  while(!all.has(x)){
   all.add(x);mask|=1n<<BigInt(x+span);
   const y=next.get(x),q=cut.get(x),d=y-x,par=x&1;
   if(q){assert.equal(d,q.d);if(q.tag==='L')L=x;else R=x;w.push([q,x]);}
   else if(d!==-1){
    const t=['PA','MA','PT','MT','PD','MD'].find(t=>at(t,'').d===d&&at(t,'').p===par);
    assert(t);w.push([at(t,''),x]);
   }
   x=y;
  }
  assert.equal(x,r);const h=anchors(w),rr=rays(w);assert(h&&rr);
  shapes.push({L,R,gL:h.L,gR:h.R,aa:h.aa,tt:h.tt,w,rr,mask,span});
 }
 assert.equal(shapes.length,6);assert.equal(all.size,2*(6*DD+8));
 const P=[],list=[];let q=shapes.find(x=>x.L===null);
 while(q){
  list.push({q,t:0});
  if(q.R===null)break;
  const e=p.find(z=>z[0]===q.R);assert(e);
  const Q=shapes.find(x=>x.L===e[1]);assert(Q);
  assert.equal(q.R+shifts[e[2]],Q.L);
  assert(compatible(q,Q,e[2]));P.push(e[2]);q=Q;
 }
 assert.equal(list.length,6);
 const raw=physical(P,list,6*DD+8);
 assert(raw.every(([x,y])=>original.get(x)===y));
 return {N:6*DD+8,types:P,geometryVerified:true};
}
const upper=positiveControl();
const result=[];
for(const [W,x,y,u,b,n] of templates()){
 if(u)continue;
 let total=0,count=0,words=0,validWords=new Set(),why=Array(8).fill(0);
 for(const E of multisetWords(5,b.slice())){
  const key=E.join('');words++;
  for(const P of placements(n,6)){
   total++;
   const k=chart(W,E,P,n,true);
   if(k===0){count++;validWords.add(key);}else why[-k-1]++;
  }
 }
 result.push({W,x,y,u,words,total,count,validWords:validWords.size,why});
 console.error('done',JSON.stringify(result.at(-1)));shapeCache.clear();cachedShapes=0;suffix.clear();sfxShapes=0;if(global.gc)global.gc();
}




assert.equal(upper.N,158);
assert.deepEqual(result.map(r=>[r.W,r.x,r.y,r.why[6],r.why[7]]),[
 ['A',0,0,196,0],['A',0,1,432,0],['A',1,0,57,0],['A',1,1,197,0],['A',2,1,0,0],
 ['T',0,1,0,0],['T',0,2,220,0],['T',0,3,346,0],['T',1,2,0,0],['T',1,3,0,0]]);
assert.deepEqual([stats.sigs,stats.incomplete,stats.visit,stats.pair,stats.maxShapes],[1247,0,5426895,3281344,134090]);
console.log(JSON.stringify({upper,result,stats}));

