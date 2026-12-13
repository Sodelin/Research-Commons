import {check} from "./GeneratedChecker.mjs";
import {readFileSync} from "node:fs";
import {strict as assert} from "node:assert";

function binary(n,d) {
  if (d===0n) throw new Error("zero divisor");
  let q=0n,r=0n;
  for (const b of n.toString(2)) {
    const t=(r<<1n)+(b==="1"?1n:0n);
    q=q<<1n;
    if (t<d) r=t; else {q+=1n; r=t-d;}
  }
  return [q,r];
}
const independent=(n,d)=>[n/d,n%d];

function test() {
  let count=0;
  function trial(n,d) {
    const [q,r]=binary(n,d);
    assert.deepEqual([q,r],independent(n,d));
    assert.equal(check(n,d,q,r),true);
    assert.equal(check(n,d,q+1n,r),false);
    assert.equal(check(n,d,q,r+d),false);
    // Keep d*q+r unchanged but force the remainder out of range.
    if (q>0n) assert.equal(check(n,d,q-1n,r+d),false);
    assert.equal(check(n,d,q,n-d*q),true);
    assert.equal(check(n,d,(n-r)/d,r),true);
    count++;
  }
  for(let n=0n;n<128n;n++) for(let d=1n;d<64n;d++) trial(n,d);
  let seed=1337n;
  const mask=(1n<<256n)-1n;
  function rng(){seed=(seed*6364136223846793005n+1442695040888963407n)&mask;return seed;}
  for(let i=0;i<256;i++) {
    const x=rng(), y=rng()&((1n<<112n)-1n);
    trial(x,y+1n);
  }
  assert.equal(check(0n,0n,0n,0n),false);
  console.log("Cross-checked "+count+" producer pairs, forged claims, field recovery, and zero divisor.");
}
function parse(s, count) {
  const xs=s.trim().split(/\s+/u);
  if(xs.length!==count || !xs.every(t=>/^[0-9]+$/u.test(t))) throw new Error("invalid token record");
  return xs.map(BigInt);
}
try {
  const [mode, ...rest]=process.argv.slice(2);
  if (mode==="self-test" && !rest.length) {
    test();
  } else if ((mode==="emit-binary" || mode==="emit-library") && rest.length===2) {
    const [n,d]=parse(rest.join(" "),2);
    const [q,r]=(mode==="emit-binary"?binary:independent)(n,d);
    console.log([n,d,q,r].join(" "));
  } else if ((mode==="check" || mode==="check-q") && !rest.length) {
    const z=parse(readFileSync(0,"utf8"),mode==="check"?4:3);
    if (mode==="check-q") z.push(z[0]-z[1]*z[2]);
    const ok=z[3]>=0n && check(...z);
    console.log(ok?"VALID":"INVALID");
    if(!ok) process.exitCode=1;
  } else {
    throw new Error("usage: self-test | emit-binary n d | emit-library n d | check < n-d-q-r | check-q < n-d-q");
  }
} catch (e) { console.error(e.message); process.exitCode=2; }
