'use strict';
const assert=require('node:assert/strict');
const gcd=(a,b)=>b?gcd(b,a%b):a;
const add=(w,a,b,n)=>{assert(n>=0);for(let i=0;i<n;i++)w.push([a,b]);};
function literal(a,b,m,w,ca,cT,k=ca+cT){
 const D=a+b,T=a+2*b,R=new Set(),C=new Set(),P=new Map(),M=new Map();
 let x=0;
 for(const [p,q] of w){
  const y=x+p; assert(!R.has(x)&&!C.has(y),JSON.stringify({a,b,m,x,y}));
  R.add(x);C.add(y);P.set(p,(P.get(p)||0)+1);M.set(q,(M.get(q)||0)+1); x=y-q;
 }
 assert.equal(x,0);assert.equal(w.length,D*m+k);
 for(const [t,h] of [[0,a*m],[a,0],[b,-D*m],[D,b*m],[T,0]])
  assert.equal((P.get(t)||0)-(M.get(t)||0),h);
 for(const [t,c] of [[a,ca],[T,cT]]){assert.equal(P.get(t),c);assert.equal(M.get(t),c);}
}
function check(a,b,m,extra,cap){
 const D=a+b,T=a+2*b;
 const P=new Map([[0,a*m],[D,b*m]]),Q=new Map([[b,D*m]]);
 for(const t of extra){P.set(t,(P.get(t)||0)+1);Q.set(t,(Q.get(t)||0)+1);}
 const plus=[...P],minus=[...Q],N=D*m+extra.length,maxN=2*N*T+10,row=new Uint8Array(2*maxN),col=new Uint8Array(2*maxN);
 let visits=0,abort=false;const word=[];
 function go(i,r){
  if(++visits>cap){abort=true;return false;}
  if(i===N)return r===0;
  const ri=r+maxN;if(row[ri])return false;row[ri]=1;
  for(const p of plus)if(p[1]){
   const c=r+p[0],ci=c+maxN;if(col[ci])continue;
   p[1]--;col[ci]=1;
   for(const q of minus)if(q[1]&&(i>0||q[0]===a)){
    const next=c-q[0]; if(i===N-1?next!==0:row[next+maxN])continue;
    q[1]--;word.push([p[0],q[0]]);
    if(go(i+1,next))return true;
    word.pop();q[1]++;
    if(abort)break;
   }
   col[ci]=0;p[1]++;
   if(abort)break;
  }
  row[ri]=0;return false;
 }
 const yes=go(0,0);return {yes,abort,visits,word:yes?word:null};
}

function addEncoded(out,parts){for(const [a,b,n=1] of parts)add(out,a,b,n);return out;}
function one(a,b){
 const D=a+b,T=a+2*b,w=[];
 return addEncoded(w,[[D,a],[D,b,3],[0,T],[0,b],[D,b,b-2],[a,b],[0,b],[D,b,b-1],
                       [T,b],[D,a],[D,b],[a,b],[D,b,b-3]]);
}
function two(a,b){
 const D=a+b,T=a+2*b,w=[];
 return addEncoded(w,[[0,a],[0,b,2],[D,b,b-1],[D,a],[D,b,2],[a,b],[D,b,b-1],
                      [T,b],[D,b],[0,b,2],[D,b,b-2],[a,b],[0,T]]);
}
let families=0;
for(let b=3;b<=240;b++){literal(1,b,3,one(1,b),2,1);families++;}
for(let b=3;b<=240;b+=2){literal(2,b,3,two(2,b),2,1);families++;}
const formats=[
 [1,2,4,2,2,[[3,1],[3,2,2],[0,5],[0,2],[1,2],[0,2],[1,5],[3,2,2],[5,2,2],[3,1]]],
 [2,1,5,2,2,[[0,2],[0,1,3],[4,0],[3,1],[2,1],[3,2],[3,1],[2,1],[4,1],[0,1],[0,4,2]]],
 [4,1,4,2,2,[[0,4],[0,1,4],[6,1],[5,1,2],[4,1],[0,1,2],[6,1],[4,1],[0,1,2],[5,1],[0,6,2],[0,4]]],
];
const rows=[];
for(const [a,b,kMin,ca,cT,w] of formats){
 const D=a+b,T=a+2*b,S=[0,a,b,D,T].sort((x,y)=>x-y);
 for(let k=3;k<kMin;k++){
  let cases=0,visits=0;
  function extras(selected,start){
   if(selected.length===k-2){
    const c=check(a,b,3,[a,T,...selected],50000000);
    assert(!c.yes&&!c.abort,JSON.stringify({a,b,k,selected,visits:c.visits}));
    cases++;visits+=c.visits;return;
   }
   for(let i=start;i<S.length;i++)extras([...selected,S[i]],i);
  }
  extras([],0);rows.push([a,b,k,cases,visits]);
 }
 const word=addEncoded([],w);
 // Here other canceled labels may be present, so N is independently checked.
 literal(a,b,3,word,ca,cT,kMin);
 assert.equal(word.length,3*D+kMin);
}
console.log(JSON.stringify({families,censuses:rows,smallWitnesses:formats.length}));
