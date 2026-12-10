'use strict';
const assert=require('node:assert/strict');
function run(a){
const D=a+1,T=a+2,W=a+3;
const N=4*D+4,M=Array(W).fill(0),P=M.slice(),pP=P.slice(),pM=P.slice(),found=[];
P[0]=4*a;P[a]=2;P[D]=4;P[T]=2;M[1]=4*D;M[a]=2;M[T]=2;
let base=1,code=0;
for(const t of [0,a,D,T]){pP[t]=base;code+=P[t]*base;base*=P[t]+1;}
for(const t of [1,a,T]){pM[t]=base;code+=M[t]*base;base*=M[t]+1;}
const possible=[];
for(const A of [0,a,D,T])for(const B of [1,a,T])if(A!==B)possible.push([A,B,(A===a)-(B===a),(A===T)-(B===T)]);
function flag(ms,t,b){
 if(t&&b){const d=t>0?(b>0?1:0):b<0?2:4;if(!d||ms&d)return -1;return ms|d;}
 if(t){if(t<0||ms&8)return -1;return ms|8;}
 if(b){if(b>0||ms&16)return -1;return ms|16;}
 return ms;
}
const seen=new Set(),path=[],CAP=1000000;
let visits=0,aborted=false;
const key=(v,c,prev,ms)=>String.fromCharCode(...v)+','+c+','+prev+','+ms;
function go(v,c,n,prev,ms){
 if(++visits>CAP){aborted=true;return false;}
 const z=key(v,c,prev,ms);if(seen.has(z))return false;seen.add(z);
 let fa=W,fb=W,live=0;
 for(const t of [0,a,D,T])if(P[t]){fa=t;break;}
 for(const t of [1,a,T])if(M[t]){fb=t;break;}
 for(let i=0;i<W;i++){
  if(v[i]>=2){live++;if(v[i]%2===0?i<fb:i<fa)return false;}
 }
 if(live>2*n)return false;
 function advance(w,A,B,c,n,pr,mask){
  if(w[0]>=2)return false;
  w.shift();for(let i=0;i<W-1;i++)if(w[i]>=2)w[i]-=2;w.push(0);
  path.push(A<0?null:[A,B]);
  if(go(w,c,n,pr,mask))return true;
  path.pop();return false;
 }
 for(const [A,B,sa,st] of possible)if(P[A]&&M[B]){
  const next=flag(ms,prev,sa);if(next<0)continue;
  const va=v[A],vb=v[B];
  if((va&&(va<2||va%2===0))||(vb&&(vb<2||vb%2===1)))continue;
  const x=va===0?-1:(va-3)>>1,y=vb===0?-1:(vb-2)>>1;
  if(x===B){
   if(n===1&&live===2&&flag(next,st,0)===31){path.push([A,B]);return true;}
   continue;
  }
  const X=x<0?A:x,Y=y<0?B:y,w=v.slice();w[A]=w[B]=1;w[X]=2+2*Y;w[Y]=3+2*X;
  P[A]--;M[B]--;
  if(advance(w,A,B,c-pP[A]-pM[B],n-1,st,next))return true;
  M[B]++;P[A]++;
  if(aborted)return false;
 }
 const sk=flag(ms,prev,0);if(sk>=0&&v[0]<2&&live!==0){if(advance(v.slice(),-1,-1,c,n,0,sk))return true;}
 return false;
}
const ok=go(new Array(W).fill(0),code,N,0,0);
assert(!ok&&!aborted);
return [visits,seen.size];
}
const expected={"2":[100,99],"3":[546,472],"4":[1760,1490],"5":[4666,3908],"6":[10807,8977],"7":[22638,18689],"8":[43796,36039],"9":[79520,65376],"10":[137207,112857],"11":[226930,186898],"12":[362047,298703],"13":[559858,462843],"14":[842316,697889]};
const rows=[];
for(let a=2;a<=14;a++){const r=run(a);assert.deepEqual(r,expected[a]);rows.push([a,...r]);}
console.log(JSON.stringify({bound:'m=4,a=2..14,saturation excluded',rows,maxVisits:Math.max(...rows.map(x=>x[1]))}));

