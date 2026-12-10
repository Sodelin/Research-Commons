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
 if(!M[5]&&E[4]===0){
  let hi=4;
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
 return 0;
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
const result=[], six=[];
for(const [W,x,y,u,b,n] of templates()){
 let total=0,count=0,words=0,validWords=new Set(),why=Array(6).fill(0);
 for(const E of multisetWords(5,b.slice())){
  const key=E.join('');words++;
  for(const P of placements(n,6)){
   total++;
   const k=chart(W,E,P,n,true);
   if(k===0){count++;validWords.add(key);if(W==='A'&&x===0&&y===0&&u===1) six.push([E.slice(),P.map(v=>v.slice())]);}else why[-k-1]++;
  }
 }
 result.push({W,x,y,u,words,total,count,validWords:validWords.size,why});
}

assert.deepEqual(result.map(r=>r.count),[400,6,1296,0,57,0,527,0,0,0,464,72,852,18,0,17,66,10]);
const total=result.reduce((x,r)=>x+r.total,0),survive=result.reduce((x,r)=>x+r.count,0);
assert.deepEqual([result.length,total,survive,memory.size,chartQueries,ignoredBig,maxH],[18,324240,3785,232,37908,29,9]);

const expected=[];
for(const [E,j] of [[[2,0,3,0,3],0],[[3,0,2,0,3],2],[[3,0,3,0,2],4]])for(const b of [0,1]){
 const P=Array.from({length:6},()=>[0,0,0,0]);P[j+b]=[0,1,0,1];P[j+1-b]=[0,2,0,0];expected.push([E,P]);
}
assert.deepEqual(six,expected);
console.log(JSON.stringify({total,survive,six,result,signatures:memory.size,chartQueries,ignoredBig,maxH}));

