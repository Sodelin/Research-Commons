import {check} from './CheckSecantWindows.mjs';
import assert from 'node:assert/strict';
function slow(x,y,w,en,ed) {
  for(let a=0;a<x.length;a++)for(let b=a+1;b<x.length;b++)
    for(let c=0;c<x.length;c++)for(let d=c+1;d<x.length;d++){
      if(x[Math.max(b,d)]-x[Math.min(a,c)]>w)continue;
      const u=x[b]-x[a],v=x[d]-x[c],z=(y[b]-y[a])*v-(y[d]-y[c])*u;
      if(ed*(z<0n?-z:z)>en*u*v)return false;
    }
  return true;
}
let cases=0;
for(const x of [[0n,1n,2n,3n,4n],[0n,1n,2n,6n,7n],[0n,4n,5n,7n,8n]]) {
  for(let code=0;code<243;code++){
    let q=code; const y=Array.from({length:x.length},()=>{const d=BigInt(q%3)-1n;q=Math.floor(q/3);return d;});
    for(let w=0n;w<=9n;w++)for(const [en,ed] of [[0n,1n],[1n,2n],[1n,1n],[2n,1n]]){
      const a=check(x,y,w,en,ed);
      assert.equal(a.ok,slow(x,y,w,en,ed));
      if(!a.ok){
        const l=a.lowEdge,h=a.highEdge,edl=x[l+1]-x[l],edh=x[h+1]-x[h];
        assert(x[Math.max(l,h)+1]-x[Math.min(l,h)]<=w);
        assert(ed*((y[h+1]-y[h])*edl-(y[l+1]-y[l])*edh)>en*edl*edh);
      }
      cases++;
    }
  }
}
assert.throws(()=>check([0n,0n],[0n,1n],1n,1n,1n),RangeError);
console.log(cases);
