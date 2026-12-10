// Check the finite literal motifs themselves against a virtual entering path.
for(const [t,words] of [[4,["s 40 14 12 40 s 04","41 s s 02 40 01 04","21 24 20 41 s 04"]],
  [5,["s 10 50 12 s 05","51 s s 52 02 s 05","25 20 20 50 s 01 05"]]]){
  for(const word of words){
    const src=new Map([[1,t-1]]), dst=new Set([t-1]); let r=0;
    for(const w of word.split(" ")){
      if(w!=="s"){const x=Number(w[0])+r,y=Number(w[1])+r;
        if(src.has(x)||dst.has(y))throw Error("motif degree");src.set(x,y);dst.add(y);}
      r++;
    }
    let v=r+1, n=0;
    while(src.has(v)){v=src.get(v);if(++n>src.size)throw Error("motif cycle");}
    if(n!==src.size||v!==r+t-1||[...src.keys()].some(x=>x>=r&&x!==r+1)||
      [...dst].some(x=>x>=r&&x!==r+t-1))throw Error("motif frontier");
  }
}
function verify(t,x,y){
  let r=0;const rows=[];
  const skip=k=>{if(k<0)throw Error('skip');r+=k;};
  const a=(a,b)=>rows.push([r++,a,b]);
  const plus=()=>{a(2,1);a(t,1);skip(t-3);a(0,t);};
  const minus=()=>{skip(1);a(1,0);a(t,0);skip(t-5);a(1,2);skip(1);a(0,t);};
  const yp=()=>{a(t,1);skip(2);a(t,1);for(let j=0;j<t-6;j++)a(0,1);a(0,2);a(0,2);skip(1);a(0,t);};
  const ym=()=>{a(2,t);a(2,0);a(2,0);a(t,0);for(let j=0;j<t-5;j++)a(1,0);skip(1);a(0,1);a(0,t);};
  a(2,t);
  const play=s=>{for(const w of s.split(" ")) if(w==="s")skip(1);else a(Number(w[0]),Number(w[1]));};
  const literal=t===4 ? ["s 40 14 12 40 s 04","41 s s 02 40 01 04","21 24 20 41 s 04"] :
    t===5 ? ["s 10 50 12 s 05","51 s s 52 02 s 05","25 20 20 50 s 01 05"] : null;
  for(let j=0;j<Math.abs(y);j++) if(literal)play(literal[y>0?1:2]);else (y>0?yp:ym)();
  const dx=y>=0 ? y*(t<=5?2:t-3) : (-y)*(t===4?0:4-t);
  const xx=x-dx;
  for(let j=0;j<Math.abs(xx);j++) if(literal&&xx<0)play(literal[0]);else (xx>0?plus:minus)();
  a(t,1);skip(t-3);a(1,2);
  const c=[0,0,0,0],s=new Map,ind=new Set;
  if(new Set(rows.map(z=>z[0])).size!==rows.length)throw Error('row');
  for(const [i,j,k] of rows){if(j===k||s.has(i+j)||ind.has(i+k))throw Error('column');
    s.set(i+j,i+k);ind.add(i+k);c[j===t?3:j]++;c[k===t?3:k]--;}
  if(String(c)!==String([x,-2*x+(t-2)*y,x-(t-1)*y,y]))throw Error('profile');
  const start=s.keys().next().value;
  let p=start, n=0;
  do{p=s.get(p);if(p===undefined||++n>rows.length)throw Error('cycle');}while(p!==start);
  if(n!==rows.length)throw Error('disconnected');
}
let count=0;
for(let t=4;t<=32;t++)for(let x=-8;x<=8;x++)for(let y=-5;y<=5;y++){verify(t,x,y);count++}
console.log(count+" profiles verified");
