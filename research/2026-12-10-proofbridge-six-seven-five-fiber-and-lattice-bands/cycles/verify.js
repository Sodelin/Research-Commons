// Node verify.js. Exact compressed two-pair test and literal ladder replay.
const assert=(x,m)=>{if(!x)throw Error(m)};
const eq=(a,b)=>String(a)===String(b);
const profile=(S,m)=>S.map(x=>x===0||x===2?m:x===1?-2*m:0);
function literal(S,m,steps,n){
 let r=0;const R=new Set,C=new Set,p=new Map(S.map(x=>[x,0]));
 for(const [a,b] of steps){
  assert(p.has(a)&&p.has(b)&&!R.has(r)&&!C.has(r+a),'literal row/column collision');
  R.add(r);C.add(r+a);p.set(a,p.get(a)+1);p.set(b,p.get(b)-1);r+=a-b;
 }
 assert(r===0&&R.size===n&&eq(S.map(x=>p.get(x)),profile(S,m)),'literal closure/profile');
}
function expand(blocks){
 const E=[];
 for(const [a,b,l] of blocks){E.push([a,b]);for(let i=0;i<Math.abs(l);i++)E.push([l>0?2:0,1]);}
 return E;
}
function checkBlocks(blocks){
 let x=0;const A=[];
 for(const [a,b,l] of blocks){const s=x+a-b;x=s+l;A.push([Math.min(s,x),Math.max(s,x),s,b]);}
 if(x!==0)return false;
 for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++){
  const [l,h,s,t]=A[i],[l2,h2,s2,t2]=A[j];
  if(i!==j&&Math.max(l,l2)<=Math.min(h,h2))return false;
  if(i!==j&&s+t===s2+t2)return false;
  const w=s+t-1;if(w>=l2&&w<=h2&&w!==s2)return false;
 }
 return true;
}
function patterns(x,y){
 const T=[x,y],out=[],p=[];
 function dfs(a,b,n0,n2){
  if(a===3&&b===3){out.push({p:p.slice(),n0,n2});return;}
  for(let i=-1;i<2;i++)if(i<0||!(a>>i&1))for(let j=-1;j<2;j++)if(j<0||!(b>>j&1)){
   if(i<0&&j<0||!p.length&&i!==0)continue;
   const aa=i<0?[0,2]:[T[i]],bb=j<0?1:T[j];
   for(const x of aa){p.push([x,bb]);dfs(a|(i<0?0:1<<i),b|(j<0?0:1<<j),n0+ +(i<0&&x===0),n2+ +(i<0&&x===2));p.pop();}
  }
 }
 dfs(0,0,0,0);return out;
}
function solve(S,m,stats){
 for(let i=0;i<S.length;i++)for(let j=0;j<=i;j++)for(const {p,n0,n2} of patterns(S[i],S[j])){
  if(m<n0||m<n2)continue;
  const ls=[],A=[];
  function alloc(k,x,u,d){
   if(k===p.length){if(u||d)return null;const b=p.map(([a,c],i)=>[a,c,ls[i]]);stats.blocks++;return checkBlocks(b)?b:null;}
   const s=x+p[k][0]-p[k][1];
   for(let l=-d;l<=u;l++){
    if(k+1===p.length&&(u-Math.max(l,0)||d+Math.min(l,0)))continue;
    const e=s+l,lo=Math.min(s,e),hi=Math.max(s,e);if(A.some(([a,b])=>Math.max(lo,a)<=Math.min(hi,b)))continue;
    A.push([lo,hi]);ls.push(l);
    const got=alloc(k+1,e,u-Math.max(l,0),d+Math.min(l,0));if(got)return got;
    ls.pop();A.pop();
   }
   return null;
  }
  const got=alloc(0,0,m-n2,m-n0);
  if(got)return got;
 }
 return null;
}
function perm(values,step){
 const v=[...new Set(values)],cnt=v.map(x=>values.filter(y=>x===y).length),seq=[];
 function f(){if(seq.length===values.length)return step(seq);for(let j=0;j<v.length;j++)if(cnt[j]){cnt[j]--;seq.push(v[j]);if(f())return true;seq.pop();cnt[j]++;}return false;}
 return f();
}
function brute(S,m,stats){
 for(let i=0;i<S.length;i++)for(let j=0;j<=i;j++){
  const A=[...Array(m).fill(0),...Array(m).fill(2),S[i],S[j]],B=[...Array(2*m).fill(1),S[i],S[j]];
  const works=perm(A,a=>perm(B,b=>{
   stats.traversals++;
   let r=0;const R=new Set,C=new Set;
   for(let i=0;i<a.length;i++){
    if(R.has(r)||C.has(r+a[i]))return false;
    R.add(r);C.add(r+a[i]);r+=a[i]-b[i];
   }
   assert(r===0,'balanced steps did not close');return true;
  }));if(works)return true;
 }
 return false;
}
const stats={blocks:0,traversals:0};let syntheticLadders=0,comparisons=0,menuCases=0;
for(let R=3;R<=70;R++)for(let j=0;j<=R-3;j++){
 const t=R+1,m=R+j,B=[[t,1,-(R-2)],[0,t,-j],[0,t,j+2],[t,1,R-2]];
 assert(checkBlocks(B),'symbolic ladder collision');literal([0,1,2,t],m,expand(B),2*m+2);syntheticLadders++;
}
for(const S of [[0,1,2],[0,1,2,3],[0,1,2,4],[-1,0,1,2],[-2,0,1,2,4],[-3,0,1,2,5],[0,1,2,6],[0,1,2,3,4]]){
 for(let m=2;m<=4;m++){
  const w=solve(S,m,stats);assert(!!w===brute(S,m,stats),'compressed and literal traversal disagree');
  if(w)literal(S,m,expand(w),2*m+2);comparisons++;
 }
}
const borderline=[];
for(let R=2;R<=12;R++){
 const S=[0,1,2,R+1],r=[];
 for(let m=R;m<=2*R-1;m++){
  const w=solve(S,m,stats);if(w)literal(S,m,expand(w),2*m+2);
  if(m<=2*R-3)assert(w,'ladder window not found by exact checker');
  r.push([m,!!w]);menuCases++;
 }
 borderline.push({S,tested:r.slice(-2)});
}
for(let R=3;R<=8;R++)for(const S of [[1-R,0,1,2,R+1],[1-R,0,1,2,R],[0,1,2,R,R+1]]){
 for(let m=2*R-2;m<=2*R-1;m++){
  const w=solve(S,m,stats);if(w)literal(S,m,expand(w),2*m+2);
  menuCases++;if(w)borderline.push({S,m,w});
 }
}
console.log(JSON.stringify({directLadders:syntheticLadders,compressedVsLiteral:comparisons,additionalMenuCases:menuCases,...stats,borderline}));
