'use strict';
// Each two-digit token names a + and - index in [0,1,a,a+1,a+2].
// Ij repeats (0,1) on j rows; sj skips j unused rows.
const assert=require('node:assert/strict');
const words=new Map([
 [
  10,
  "31 I8 04 41 21 I8 02 41 21 I6 02 I2 41 21 I4 02 I4 41 21 I2 02 I6 31 31 04 02 s6 31 31 s1 02 I7 31 s1 I7 04 21 s8 31 s1 I7 04 21 s8 31 s1 I9"
 ],
 [
  11,
  "31 I9 04 41 21 I9 02 41 21 I7 02 I2 41 21 I5 02 I4 41 21 I3 02 I6 31 s1 31 04 02 s6 31 s1 31 s1 02 I7 s1 31 s1 I8 04 21 s9 31 s1 I8 04 21 s9 31 s1 I10"
 ],
 [
  12,
  "31 I10 04 41 21 I10 02 41 21 I8 02 I2 41 21 I6 02 I4 41 21 I4 02 I6 31 s2 31 04 02 s6 31 s2 31 s1 02 I7 s2 31 s1 I9 04 21 s10 31 s1 I9 04 21 s10 31 s1 I11"
 ],
 [
  13,
  "31 I11 04 41 21 I11 02 41 21 I9 02 I2 41 21 I7 02 I4 41 21 I5 02 I6 31 s3 31 04 02 s6 31 s3 31 s1 02 I7 s3 31 s1 I10 04 21 s11 31 s1 I10 04 21 s11 31 s1 I12"
 ],
 [
  14,
  "31 I12 04 41 21 I12 02 41 21 I10 02 I2 41 21 I8 02 I4 41 21 I6 02 I6 31 s4 31 04 02 s6 31 s4 31 s1 02 I7 s4 31 s1 I11 04 21 s12 31 s1 I11 04 21 s12 31 s1 I13"
 ]
]);
function decode(a,word){
 const M=[0,1,a,a+1,a+2],R=[];let r=0;
 for(const t of word.split(' ')){
  if(t[0]==='s'){r+=Number(t.slice(1));continue;}
  if(t[0]==='I'){for(let j=0;j<Number(t.slice(1));j++)R.push([r++,0,1]);continue;}
  assert(/^[0-4]{2}$/.test(t));R.push([r++,M[t[0]],M[t[1]]]);
 }
 return R;
}
function verify(a,R){
 const D=a+1,T=a+2,M=[0,1,a,D,T],p=Array(5).fill(0),n=p.slice(),col=new Map(),incoming=new Set(),rows=new Map();
 assert.equal(R.length,8*D+10);
 for(const [r,x,y] of R){
  const i=M.indexOf(x),j=M.indexOf(y);assert(Number.isSafeInteger(r)&&i>=0&&j>=0&&i!==j);
  assert(!rows.has(r)&&!col.has(r+x)&&!incoming.has(r+y));
  rows.set(r,[x,y]);col.set(r+x,r+y);incoming.add(r+y);p[i]++;n[j]++;
 }
 assert.deepEqual(p.map((q,i)=>q-n[i]),[8*a,-8*D,0,8,0]);
 assert.deepEqual(p.map((q,i)=>Math.min(q,n[i])),[0,0,6,0,4]);
 const start=col.keys().next().value,seen=new Set();let x=start;
 while(!seen.has(x)){assert(col.has(x));seen.add(x);x=col.get(x);}
 assert(x===start&&seen.size===R.length);
 const crossings=[0,0,0,0]; // ++, --, up, down
 const sign=(v,t)=>v?+(v[0]===t)-+(v[1]===t):0;
 for(const [r,v] of rows){const t=sign(v,T),a0=sign(rows.get(r+1),a);if(t&&a0)crossings[t>0?(a0>0?0:2):(a0<0?1:3)]++;}
 assert.deepEqual(crossings,[4,1,0,2]);
 return {a,N:R.length,profile:p.map((q,i)=>q-n[i]),canceled:p.map((q,i)=>Math.min(q,n[i])),crossings};
}
function insert(a,R){
 assert(a>=14);
 const forbidden=new Set(),mod=(x,n)=>((x%n)+n)%n;
 for(const [r,p,n] of R){
  if(p===a||n===a)forbidden.add(mod(r,a));
  if(p===a+2||n===a+2)forbidden.add(mod(r+1,a));
 }
 assert(forbidden.size<=13);
 const s=Array.from({length:a},(_,i)=>i).find(i=>!forbidden.has(i));assert(s!==undefined);
 const gR=r=>r+Math.floor((r-s)/a),gC=j=>j+Math.floor((j-s-1)/a),Y=[];
 function mapped(r,t){
  const h=+(t>=a);return h*(a+1)+gC(r+t-h*a)-gR(r);
 }
 for(const [r,p,n] of R){
  const x=gR(r),y=mapped(r,p),z=mapped(r,n);
  assert(n!==0&&z===n+(n>=a));
  if(y===-1){assert(p===0&&mod(r,a)===s);Y.push([x,0,z],[x-1,0,1]);}
  else {assert.equal(y,p+(p>=a));Y.push([x,y,z]);}
 }
 assert.equal(Y.length,R.length+8);
 const o=Math.min(...Y.map(x=>x[0]));return Y.map(([r,p,n])=>[r-o,p,n]).sort((x,y)=>x[0]-y[0]);
}
const out=[];let last;
for(const [a,word] of words){last=decode(a,word);out.push(verify(a,last));}
for(let a=14;a<20;a++){last=insert(a,last);out.push(verify(a+1,last));}
console.log(JSON.stringify(out));
