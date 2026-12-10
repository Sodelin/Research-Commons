'use strict';
const fs=require('node:fs'),crypto=require('node:crypto'),assert=require('node:assert/strict');
const [longPath,eightPath]=process.argv.slice(2);
function load(path,sha,cut,exports){
 assert(path);
 const s=fs.readFileSync(path,'utf8');assert.equal(crypto.createHash('sha256').update(s).digest('hex'),sha);
 const i=s.indexOf(cut);assert(i>=0);
 return new Function('require',s.slice(0,i)+'\nreturn '+exports)(require);
}
const L=load(longPath,'48fb544a7a2ef99bf82b2038697c9f9e871c71b9a3525814230287af72380dfa','if(process.env.N!==undefined)','{build,verifyRows}');
const E=load(eightPath,'67b097aa794bbbad3d3b2dcb85af68bfa68aa5ce36f92de7b4550c39e0e578ec','const out=[];let last;','{words,decode,verify}');
function build(a){
 const D=a+1,T=a+2;
 let R,c;
 if(a>=12){const o=L.build(1,a);R=o.R;c=o.cuts[1];}
 else {R=E.decode(a,E.words.get(a));E.verify(a,R);c=R.at(-1)[0]-(a-2);}
 const prefix=R.filter(([r])=>r<c),suffix=R.filter(([r])=>r>=c);
 assert.equal(suffix.length,a-1);
 suffix.forEach((p,i)=>assert.deepEqual(p,[c+i,0,1]));
 let r=c;
 const A=prefix.slice(),I=n=>{for(let j=0;j<n;j++)A.push([r++,0,1]);};
 function J(){A.push([r++,0,a]);}
 function B(){A.push([r++,D,1]);}
 function L0(){A.push([r++,0,T]);}
 function F(){A.push([r++,a,1]);}
 function E0(){A.push([r++,T,1]);}
 if(a>=12){
  // W = I^(a-3) J B s^(a-2) L F s^(a-2) E s I.
  I(a-3);J();B();r+=a-2;L0();F();r+=a-2;E0();r++;I(1);
 }else{
  // V1 Z = [I^(a-3) J E F I J s^(a-5) Ii B s] [I^(a-3) L F s^(a-2) B s].
  I(a-3);J();E0();F();I(1);J();r+=a-5;I(2);B();r++;
  I(a-3);L0();F();r+=a-2;B();r++;
 }
 for(const [q,x,y] of suffix)A.push([q+r-c,x,y]);
 L.verifyRows(a,10,13,A);
 return A;
}
if(process.env.GAP!==undefined){
 const a=Number(process.env.GAP),out=build(a);console.log(JSON.stringify({a,N:out.length,...(process.env.ROWS==='1'?{rows:out}:{})}));
}else{
 let n=0,rows=0;for(let a=10;a<=70;a++){const q=build(a);n++;rows+=q.length;}
 console.log(JSON.stringify({cases:n,rows}));
}
