'use strict';
const assert=require('node:assert/strict');
const V=[[0,0],[-1,0],[-1,1],[1,1],[-1,-1]];
function edge(t,s,h){return [[4*s-1,4*h],[4*(s+V[t][0]),4*(h+V[t][1])]];}
function orient(a,b,c){return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);}
function same(a,b){return a[0]===b[0]&&a[1]===b[1];}
function interior(a,b,c){return orient(a,b,c)===0&&!same(a,c)&&!same(b,c)&&
 (c[0]-a[0])*(c[0]-b[0])+(c[1]-a[1])*(c[1]-b[1])<0;}
function cross(a,b,c,d){return orient(a,b,c)*orient(a,b,d)<0&&orient(c,d,a)*orient(c,d,b)<0;}
let comparisons=0;
for(const allowed of [[0,1,2],[0,1,2,3],[0,1,2,4]])for(const t of allowed){
 const [a,b]=edge(t,0,0),actual=[];
 for(const u of allowed)for(let s=-3;s<=3;s++)for(let h=-3;h<=3;h++){
  if(t===u&&s===0&&h===0)continue;
  const [c,d]=edge(u,s,h);
  assert(!interior(a,b,c)&&!interior(a,b,d)&&!interior(c,d,a)&&!interior(c,d,b));
  if(cross(a,b,c,d))actual.push([u,s,h]);comparisons++;
 }
 const expected=t===3?[[2,1,0]]:t===4?[[2,0,-1]]:
  t===2&&allowed.includes(3)?[[3,-1,0]]:t===2&&allowed.includes(4)?[[4,0,1]]:[];
 assert.deepEqual(actual,expected);
}
function gcd(a,b){return b?gcd(b,a%b):a;}
let witnesses=0;
for(let a=1;a<=18;a++)for(let b=1;b<=18;b++)if(gcd(a,b)===1){
 const D=a+b,rows=new Set(),cols=new Set(),plus=new Map();let x=0;
 for(let i=0;i<D;i++){
  assert(!rows.has(x));rows.add(x);
  const y=(x+b)%D,A=y-x===b?D:0,c=x+A;
  assert.equal(c,y+a);assert(!cols.has(c));cols.add(c);plus.set(A,(plus.get(A)||0)+1);x=y;
 }
 assert.equal(x,0);assert.equal(plus.get(0),b);assert.equal(plus.get(D),a);
 assert.equal(new Set([0,-a,b]).size,3);assert.equal(new Set([0,b,D]).size,3);
 witnesses+=2;
}
console.log(JSON.stringify({comparisons,witnesses}));
