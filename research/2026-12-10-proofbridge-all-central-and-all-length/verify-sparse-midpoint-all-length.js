const assert = require('node:assert/strict');

function verifyCycle(rows,plus,minus,m) {
  const N=rows.length;
  assert.equal(N,plus.length); assert.equal(N,minus.length);
  assert.equal(new Set(rows).size,N);
  const cp=rows.map((r,i)=>r+plus[i]),cm=rows.map((r,i)=>r+minus[i]);
  assert.equal(new Set(cp).size,N); assert.equal(new Set(cm).size,N);
  cp.forEach((c,i)=>assert.equal(c,cm[(i+1)%N]));
  const hist=new Map();
  plus.forEach(a=>hist.set(a,(hist.get(a)||0)+1));
  minus.forEach(b=>hist.set(b,(hist.get(b)||0)-1));
  hist.forEach((v,k)=>assert.equal(v,k===1?-2*m:k===0||k===2?m:0));
  assert.equal(hist.get(0),m);assert.equal(hist.get(1),-2*m);assert.equal(hist.get(2),m);
}

function cycle(R,k,A,reflect=false) {
 const m=1+(k-1)*(R-2)+A,t=R+1;
 const B=[[t,1,A]];
 if(k===1){B.push([2,t,-A-1]);}
 else {
  for(let i=1;i<k;i++)B.push([t,1,R-2]);
  B.push([2,t,3-R]);
  for(let i=2;i<k;i++)B.push([0,t,3-R]);
  B.push([0,t,-A-1]);
 }
 const steps=[];
 const fix=([a,b])=>reflect?[2-a,2-b]:[a,b];
 for(const [a,b,l] of B) {
  steps.push(fix([a,b]));
  for(let i=0;i<Math.abs(l);i++) steps.push(fix([l>0?2:0,1]));
 }
 const rows=[],plus=[],minus=steps.map((_,i)=>steps[(i+steps.length-1)%steps.length][1]);
 let r=0;
 for (const [a,b] of steps) { rows.push(r);plus.push(a);r+=a-b; }
 assert.equal(r,0);assert.equal(rows.length,2*m+k);
 assert.equal(plus.filter(a=>a===(reflect?2-t:t)).length,k);
 assert.equal(minus.filter(b=>b===(reflect?2-t:t)).length,k);
 verifyCycle(rows,plus,minus,m);
}
let cases=0;
for(let R=3;R<=48;R++)for(let k=1;k<=12;k++)for(let A=1;A<=R-2;A++){
 cycle(R,k,A);cycle(R,k,A,true);cases+=2;
}
verifyCycle([0,1],[2,0],[1,1],1);
console.log(JSON.stringify({radius:[3,48],extraPairs:[1,12],cases,reflections:true,primitive:true}));
