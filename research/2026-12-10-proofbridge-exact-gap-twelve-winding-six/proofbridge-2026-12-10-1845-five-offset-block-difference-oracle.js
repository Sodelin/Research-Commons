'use strict';
const assert = require('node:assert/strict');
const A = 'A', D = 'D', T = 'T';
const offsets = {0:[0,0], 1:[0,1], A:[1,0], D:[1,1], T:[1,2]};
const mod2 = n => ((n%2)+2)%2;
function delta([sgn,t]){
  assert((sgn==='+'||sgn==='-')&&Object.hasOwn(offsets,t));
  assert(!(sgn==='+'&&t===0)&&!(sgn==='-'&&t===1));
  const [u,v]=offsets[t],s=sgn==='+'?1:-1;
  return [2*s*u,s*(2*v-1)];
}

// Block i is after exceptional arrow i-1, before arrow i. Its lower
// endpoint has the parity of the source of arrow i.
function chart(word,order){
  const h=word.length, edges=[],rho=word.map(([s])=>+(s==='-')),w=word.map(delta);
  assert(h>0&&order.length===h&&new Set(order).size===h);
  for(const p of order)assert(Number.isInteger(p)&&p>=0&&p<h);
  for(let i=0;i<h;i++){
    const j=(i+h-1)%h;
    edges.push([j,i,w[j][0]/2,Math.floor((w[j][1]+rho[j]-rho[i])/2)]);
  }
  for(let k=0;k+1<h;k++){
    const i=order[k],n=order[k+1],j=(i+h-1)%h;
    edges.push([n,j,-w[j][0]/2,Math.floor((rho[n]-rho[j]-w[j][1]-1)/2)]);
  }
  for(const [, , u,v] of edges){assert(Math.abs(u)<=1&&Math.abs(v)<=2);}
  return {word,order,edges,rho,w,h};
}

function walkMin({edges,h}){
  const L=2*h+1,J=Array(L).fill(Infinity);
  for(let root=0;root<h;root++){
    let c=Array(h*L).fill(Infinity); c[root*L+h]=0;
    for(let d=1;d<=h;d++){
      const n=Array(h*L).fill(Infinity);
      for(const [i,j,u,v] of edges)for(let p=h-d+1;p<=h+d-1;p++){
        const t=j*L+p+u,x=c[i*L+p]+v;
        if(x<n[t])n[t]=x;
      }
      c=n;
      for(let p=h-d;p<=h+d;p++)if(c[root*L+p]<J[p])J[p]=c[root*L+p];
    }
  }
  return J;
}

function basic(C){
  const u=C.w.reduce((t,[x])=>t+x,0),v=C.h-4+C.w.reduce((t,[,y])=>t+y,0);
  return [u,v];
}
function domain(C){
  const J=walkMin(C),h=C.h; let lo=2,hi=Infinity;
  const [U,V]=basic(C);
  if(U>0)lo=Math.max(lo,Math.ceil(-V/U));
  else if(U<0)hi=Math.min(hi,Math.floor(V/(-U)));
  else if(V<0)return null;
  for(let p=0;p<J.length;p++){
    const u=p-h,v=J[p];if(v===Infinity)continue;
    if(u===0){if(v<0)return null;}
    else if(u>0)lo=Math.max(lo,Math.ceil(-v/u));
    else hi=Math.min(hi,Math.floor(v/(-u)));
  }
  return lo<=hi?[lo,hi]:null;
}

function point(C,a){
  const {edges,h,rho,w}=C, x=Array(h).fill(0);
  assert(Number.isSafeInteger(a)&&a>=2&&4*h*(a+3)+20<Number.MAX_SAFE_INTEGER);
  const [U,V]=basic(C);if(U*a+V<0)return null;
  for(let n=0;n<h;n++){
    let change=false;
    for(const [i,j,u,v] of edges){const y=x[i]+u*a+v;if(y<x[j]){x[j]=y;change=true;}}
    if(!change)break;
    if(n===h-1)return null;
  }
  const low=x.map((t,i)=>2*t+rho[i]),
        top=x.map((_,i)=>{const j=(i+h-1)%h;return low[j]+w[j][0]*a+w[j][1];});
  return {low,top};
}

function reconstruct(C,a){
  const z=point(C,a);if(z===null)return null;
  const {low,top}=z,seen=new Set(),path=[];
  for(let i=0;i<C.h;i++){
    // All arrows from top[i] to low[i] are unit descending ordinary arrows.
    for(let p=top[i];p>=low[i];p--){assert(!seen.has(p));seen.add(p);path.push(p);}
  }
  assert(path.length>=4&&path.length%2===0);
  const signed=Object.fromEntries(Object.keys(offsets).map(t=>[t,0]));
  let h=0;
  for(let i=0;i<path.length;i++){
    const x=path[i],y=path[(i+1)%path.length];
    assert.notEqual(mod2(x),mod2(y));
    const sign=mod2(x)===0?'+':'-',t=sign==='+'?(y-x+1)/2:(x-y+1)/2;
    const s=Object.keys(offsets).find(k=>offsets[k][0]*a+offsets[k][1]===t);
    assert(s!==undefined);signed[s]+=sign==='+'?1:-1;
    if(y!==x-1){const [p,q]=C.word[h++];assert.equal(sign,p);assert.equal(s,String(q));}
  }
  assert.equal(h,C.h);
  return {signed,N:path.length/2,path};
}

function extract(rows,a){
  const pos=new Map(),neg=new Map(),rpos=new Map(),rneg=new Map();
  for(let r=0;r<rows.length;r++)if(rows[r]){
    const [p,q]=rows[r];assert(p!==q);
    assert(!pos.has(r+p)&&!neg.has(r+q));pos.set(r+p,r);neg.set(r+q,r);rpos.set(r,p);rneg.set(r,q);
  }
  assert(pos.size>=2&&pos.size===neg.size);
  const raw=[],seen=new Set();let r=rpos.keys().next().value;
  while(!seen.has(r)){seen.add(r);const c=r+rpos.get(r);
    assert(neg.has(c));const t=neg.get(c);
    raw.push([2*r,2*c-1,'+',rpos.get(r)],[2*c-1,2*t,'-',rneg.get(t)]);r=t;
  }
  assert.equal(seen.size,pos.size);
  const data=raw.filter(([x,y])=>y!==x-1).map(([x,y,sgn,t])=>{
    const s=Object.keys(offsets).find(k=>offsets[k][0]*a+offsets[k][1]===t);
    assert(s!==undefined);
    return [x,y,[sgn,(s==='0'||s==='1')?+s:s]];
  });
  const word=data.map(z=>z[2]),order=word.map((_,i)=>i).sort((i,j)=>data[i][0]-data[j][0]);
  return chart(word,order);
}

function explicitCycles(a){
  const R=(x,n)=>Array(n).fill(x),I=[0,1],B=[a+1,1],J=[0,a],E=[a+2,1],F=[a,1],L=[0,a+2],s=null;
  const seed=[B,...R(I,a)],pref=R(I,a-3),V=[...pref,J,E,F,I,J,...R(s,a-5),I,I,B,s],
    Z=[...pref,L,F,...R(s,a-2),B,s], W=[...pref,J,B,...R(s,a-2),L,F,...R(s,a-2),E,s,I];
  return [seed,[B,I,...W,...R(I,a-1)],[B,I,...V,...Z,...R(I,a-1)],[B,I,...V,...Z,...W,...R(I,a-1)]];
}

function* permutations(x){
  if(x.length===0){yield [];return;}
  for(let i=0;i<x.length;i++)for(const p of permutations([...x.slice(0,i),...x.slice(i+1)]))yield [x[i],...p];
}

// Independent simple-cycle enumeration for cross-checking the min-plus walk
// implementation. Testing fixed a uses a separate Bellman-Ford construction.
function bySimpleCycles(C){
  const {h,edges}=C,adj=Array.from({length:h},(_,i)=>edges.filter(e=>e[0]===i));
  let lo=2,hi=Infinity,zero=true;
  const [U,V]=basic(C);
  if(U>0)lo=Math.max(lo,Math.ceil(-V/U));
  else if(U<0)hi=Math.min(hi,Math.floor(V/(-U)));
  else if(V<0)return null;
  function dfs(root,i,u,v,seen){
    for(const [,j,s,t] of adj[i]){
      const U=u+s,V=v+t;
      if(j===root){
        if(U>0) lo=Math.max(lo,Math.ceil(-V/U));
        else if(U<0) hi=Math.min(hi,Math.floor(V/(-U)));
        else if(V<0) zero=false;
      } else if(!seen.has(j)){seen.add(j);dfs(root,j,U,V,seen);seen.delete(j);}
    }
  }
  for(let root=0;root<h;root++)dfs(root,root,0,0,new Set([root]));
  return zero&&lo<=hi?[lo,hi]:null;
}

function replay(){
 let n=0,witness=0,finite=0,empty=0,unbounded=0,ties=0,strictFinite=0,example=null;
 const signs=[['+',1],['+',A],['+',D],['+',T],['-',0],['-',A],['-',D],['-',T]];
 // All mixed/monochrome length-three signed exceptional words and all orders.
 const check=C=>{
   const r=domain(C);assert.deepEqual(r,bySimpleCycles(C));
   if(!r)empty++;else if(r[1]===Infinity)unbounded++;else {finite++;if(r[0]>2){strictFinite++;if(!example)example={word:C.word,order:C.order,interval:r};}}
   for(let a=2;a<=12;a++){
     const ok=!!r&&r[0]<=a&&a<=r[1],z=reconstruct(C,a);
     assert.equal(!!z,ok);
     if(z){
       witness++;const g=point(C,a);
       for(let k=1;k<C.h;k++)if(g.top[C.order[k-1]]+1===g.low[C.order[k]]&&mod2(g.low[C.order[k]])===0)ties++;
     }
   }
   n++;
 };
 for(const x of signs)for(const y of signs)for(const z of signs)
   for(const p of permutations([0,1,2]))check(chart([x,y,z],p));
 let seed=0x456372ac;
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>16)%n;};
 for(let t=0;t<20000;t++){
   const h=4+rnd(5),word=Array.from({length:h},()=>signs[rnd(signs.length)]),order=word.map((_,i)=>i);
   for(let k=h-1;k>0;k--){const j=rnd(k+1);[order[k],order[j]]=[order[j],order[k]];}
   check(chart(word,order));
 }
 const fin=chart([['+',T],['-',A],['+',1],['-',0],['+',T],['-',D],['-',A]],[0,2,3,4,6,1,5]);
 assert.deepEqual(domain(fin),[3,4]);check(fin);
 // Two-color tie is valid, but retracing the same edge is not a simple cycle.
 const two=chart([['+',A],['-',A]],[0,1]);
 assert.equal(domain(two),null);assert.equal(reconstruct(two,4),null);
 for(let a=5;a<=28;a++)for(const [i,rows] of explicitCycles(a).entries()){
   const m=i+1,C=extract(rows,a),d=domain(C);
   assert.deepEqual(d,bySimpleCycles(C));assert(d&&d[0]<=a&&d[1]>=a);
   for(const b of new Set([d[0],a,d[1]===Infinity?a+10:d[1]])){
     const r=reconstruct(C,b);
     assert.deepEqual([r.signed[0],r.signed[1],r.signed.A,r.signed.D,r.signed.T],[b*m,-(b+1)*m,0,m,0]);
     assert.equal(r.N,(b+1)*m+Math.floor((3*m-2)/2));witness++;
   }
   n++;
 }
 assert(finite&&empty&&unbounded&&ties);
 console.log(JSON.stringify({charts:n,witnesses:witness,finite,strictFinite,empty,unbounded,sharedPhysicalLayerTies:ties,example}));
}

module.exports={chart,domain,point,reconstruct,extract};
if(require.main===module||!module.parent)replay();
