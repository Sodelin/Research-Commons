// Node verify.js. Literal midpoint ladder and exhaustive small one-pair checks.
const assert=(p,m)=>{if(!p)throw Error(m)},key=x=>String(x);
function literal(rows,target,N,menu){
 const src=new Map(),dst=new Map(),rset=new Set(),profile=new Map(menu.map(x=>[x,0]));
 for(const [r,a,b] of rows){
  assert(!rset.has(r)&&!src.has(r+a)&&!dst.has(r+b)&&menu.includes(a)&&menu.includes(b)&&a!==b,'row or column collision');
  rset.add(r);src.set(r+a,r);dst.set(r+b,r);
  profile.set(a,profile.get(a)+1);profile.set(b,profile.get(b)-1);
 }
 const f=new Map();
 for(const [c,r] of src){assert(dst.has(c),'unmatched column');f.set(r,dst.get(c));}
 const start=rows[0][0],seen=new Set;let r=start;
 while(!seen.has(r)){seen.add(r);assert(f.has(r),'missing permutation entry');r=f.get(r);}
 assert(r===start&&seen.size===N&&rows.length===N,'not one literal cycle');
 assert(menu.every(x=>profile.get(x)===(target.get(x)||0)),'incorrect signed profile');
 return f;
}
function ladder(g,t,m){
 const d=t-g;
 assert(d>0&&(d%g!==0||d>m*g),'ladder construction requires eligible positive bridge');
 return [[0,t,g],...Array.from({length:m-1},(_,i)=>[(i+1)*g,0,g]),[m*g,0,t],
  ...Array.from({length:m},(_,i)=>[i*g+d,2*g,g])];
}
function checkLadder(u,g,t,m){
 const x=t-u,reflection=x<g,y=reflection?2*g-x:x;
 const transform=reflection?(z=>u+2*g-z):(z=>u+z);
 const rows=ladder(g,y,m).map(([r,a,b])=>[reflection?-r:r,transform(a),transform(b)]);
 const f=literal(rows,new Map([[u,m],[u+g,-2*m],[u+2*g,m]]),2*m+1,[u,u+g,u+2*g,t]);
 const d=y-g,R=r=>reflection?-r:r;
 let sequence=[0,...Array.from({length:m},(_,j)=>d+j*g),...Array.from({length:m},(_,j)=>(m-j)*g)].map(R);
 assert(sequence.every((r,i)=>f.get(r)===sequence[(i+1)%sequence.length]),'wrong ladder permutation');
}
function multiset(values,step){
 const v=[...new Set(values)],cnt=v.map(x=>values.filter(y=>x===y).length),seq=[];
 function dfs(){
  if(seq.length===values.length)return step(seq);
  for(let j=0;j<v.length;j++)if(cnt[j]){cnt[j]--;seq.push(v[j]);if(dfs())return true;seq.pop();cnt[j]++;}
  return false;
 }
 return dfs();
}
let words=0;
function fits(g,t,m){
 const plus=[...Array(m).fill(0),...Array(m).fill(2*g),t],minus=[...Array(2*m).fill(g),t];
 return multiset(plus,A=>multiset(minus,B=>{
  words++;
  let r=0;const rset=new Set,cols=new Set;
  for(let i=0;i<A.length;i++){
   if(rset.has(r)||cols.has(r+A[i]))return false;
   rset.add(r);cols.add(r+A[i]);r+=A[i]-B[i];
  }
  assert(r===0,'balanced labels failed to close');
  return true;
 }));
}
const expect=(g,t,m)=>t%g!==0||Math.abs(t-g)>m*g;
let exhaustive=0, yes=0,traversals=0;
for(let g=1;g<=5;g++)for(let m=2;m<=4;m++)for(let t=-6*g;t<=8*g;t++){
 const expected=expect(g,t,m),actual=fits(g,t,m);
 assert(actual===expected,`exhaustive labels differ for g=${g}, t=${t}, m=${m}`);
 exhaustive++;if(actual)yes++;
}
for(const u of [-23,0,17])for(let g=1;g<=14;g++)for(let m of [2,3,8,15,64]){
 const T=[u+g+(m+1)*g,u+g-(m+1)*g,u+1,u+3*g+1,u-g-1];
 for(const t of T)if(expect(g,t-u,m)){checkLadder(u,g,t,m);traversals++;}
}
console.log(JSON.stringify({exhaustiveMenusAndMultipliers:exhaustive,attainingOneExtra:yes,traversalWordsExamined:words,directLiteralLadderCycles:traversals}));
