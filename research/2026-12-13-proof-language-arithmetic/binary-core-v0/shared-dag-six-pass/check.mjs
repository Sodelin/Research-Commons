// Independent replay of the shared-node scheme using exact BigInt.
function build(n) {
  const r = [];
  let k = 1, p = 0;
  const add = (i,j) => (r.push([i,j]), r.length);
  for (const bit of n.toString(2).slice(1)) {
    let d = p;
    for (let i = 0; i < k; ++i) d = add(d,d);
    p = add(d,p);
    k += k;
    if (bit === '1') {
      p = add(add(p,p),0);
      ++k;
    }
  }
  return {rows:r, used:p, next:add(p,0)};
}
function replay(rows, atom, op) {
  const values = [atom];
  for (const [l,r] of rows) {
    if (!Number.isSafeInteger(l) || !Number.isSafeInteger(r) ||
        l < 0 || r < 0 || l >= values.length || r >= values.length) return null;
    values.push(op(values[l],values[r]));
  }
  return values;
}
let rows = 0;
for (let n = 1; n <= 512; ++n) {
  const {rows:r,used,next} = build(n);
  const v = replay(r,1n,(a,b)=>a+b);
  const parity = replay(r,true,(a,b)=>a!==b);
  const bits=n.toString(2);
  const expectedLength=n+bits.length+bits.replaceAll('0','').length-2;
  if (v[used] + 1n !== 1n << BigInt(n) || v[next] !== v[used]+1n ||
      r.length !== expectedLength || !parity[used] || parity[next]) throw Error(n);
  rows += r.length;
}
if (replay([[0,1]],1n,(a,b)=>a+b) !== null) throw Error('forward reference');
console.log('512 exact cases; '+rows+' rows; counts and parity; forward reference rejected');
