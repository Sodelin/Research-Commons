'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs'),crypto=require('node:crypto');
const input=fs.readFileSync(process.argv[2]);
assert.equal(crypto.createHash('sha256').update(input).digest('hex'),
 '67b097aa794bbbad3d3b2dcb85af68bfa68aa5ce36f92de7b4550c39e0e578ec');
let base=input.toString('utf8');
base=base.slice(0,base.indexOf('const out=[];let last;'));
const old='const s=Array.from({length:a},(_,i)=>i).find(i=>!forbidden.has(i));';
assert.equal(base.split(old).length,2);
base=base.replace(old,'const cut=R.at(-1)[0]-(a-2),s=Array.from({length:a},(_,i)=>i).find(i=>!forbidden.has(i)&&i!==mod(cut-1,a));');
new Function('require',base+`
function frontier(a,R,c){
 const indeg=new Set(),out=new Set();
 for(const [r,p,n] of R)if(r<c){out.add(r+p);indeg.add(r+n);}
 const xs=[...new Set([...out,...indeg])].filter(x=>x>=c).sort((x,y)=>x-y).map(x=>[x-c,+out.has(x),+indeg.has(x)]);
 assert.deepEqual(xs,[[0,0,1],[a-1,1,0]]);
}
function report(a,R){
 verify(a,R);
 assert.deepEqual(R.slice(0,2),[[0,a+1,1],[1,0,1]]);
 const cut=R.at(-1)[0]-(a-2),tail=R.filter(q=>q[0]>=cut);
 assert.equal(tail.length,a-1);assert(tail.every((q,i)=>q[0]===cut+i&&q[1]===0&&q[2]===1));
 frontier(a,R,2);frontier(a,R,cut);
 const mid=R.filter(q=>q[0]>=2&&q[0]<cut),h=new Map([0,1,a,a+1,a+2].map(x=>[x,0]));
 for(const [,p,n] of mid){h.set(p,h.get(p)+1);h.set(n,h.get(n)-1);}
 assert.equal(mid.length,7*(a+1)+10);assert.deepEqual([...h.values()],[7*a,-7*(a+1),0,7,0]);
 return [a,cut,mid.length];
}
const table=[];let last;
for(const [a,w] of words){last=decode(a,w);table.push(report(a,last));}
for(let a=14;a<20;a++){last=insert(a,last);table.push(report(a+1,last));}
console.log(JSON.stringify(table));
`)(require);
