import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const legacy = fileURLToPath(new URL('./NativeMesh.mjs', import.meta.url));
const verify = wire => {
  const r = spawnSync(process.execPath, [legacy], { input: wire, encoding: 'utf8' });
  if (r.error) throw r.error;
  return [r.status, r.stdout.trim()];
};
const decode = s => s.trim().split(/[ \t\r\n]+/).map(BigInt);
const encode = xs => xs.join(' ') + '\n';
function refresh(xs, index, left, right) {
  const [n, en, ed, rect, defect, ...widths] = xs;
  if (!Number.isSafeInteger(index) || index < 0 || index >= widths.length ||
      left <= 0n || right <= 0n || left+right !== widths[index])
    throw Error('split changes footprint or fails positivity');
  const shift = 2n*left*right;
  return [n,en,ed,rect+shift,defect-shift,
    ...widths.slice(0,index),left,right,...widths.slice(index+1)];
}
// Independent whole replay reconstructs prefix locations and each contribution.
function rowsOf(widths) {
  let start=0n;
  return widths.map(w=>{const row=[start,w,2n*start*w,w*w];start+=w;return row;});
}
function checkLocal(xs, i, a, b) {
  const oldRows=rowsOf(xs.slice(5)), after=refresh(xs,i,a,b);
  const newRows=rowsOf(after.slice(5));
  assert.equal(encode(oldRows.slice(0,i).flat()),encode(newRows.slice(0,i).flat()));
  assert.equal(encode(oldRows.slice(i+1).flat()),encode(newRows.slice(i+2).flat()));
  const sums=newRows.reduce(([l,r],x)=>[l+x[2],r+x[3]],[0n,0n]);
  assert.deepEqual(after.slice(3,5),sums);
  return after;
}
const old='6 1 3 22 14 1 2 3\n';
assert.deepEqual(verify(old),[0,'VALID fail']);
const next=encode(checkLocal(decode(old),1,1n,1n));
assert.equal(next,'6 1 3 24 12 1 1 1 3\n');
assert.deepEqual(verify(next),[0,'VALID pass']);
assert.deepEqual(verify('6 1 3 24 12 1 1 1 2\n'),[1,'REJECT partition']);
assert.throws(()=>refresh(decode(old),1,1n,2n),/footprint/);
let count=0;
function exercise(n,left,widths) {
  if (left>0n) {
    for(let w=1n;w<=left;w++)exercise(n,left-w,[...widths,w]);
    return;
  }
  const totals=rowsOf(widths).reduce(([l,r],x)=>[l+x[2],r+x[3]],[0n,0n]);
  widths.forEach((w,i)=>{
    for(let a=1n;a<w;a++){checkLocal([n,0n,1n,...totals,...widths],i,a,w-a);count++;}
  });
}
for(let n=1n;n<=9n;n++)exercise(n,n,[]);
console.log('Original verifier: valid miss became valid pass at exact tolerance equality.');
console.log('Untouched contribution records: byte-identical on both sides of the split.');
console.log('Wrong-footprint and tampered flat-certificate tests rejected.');
console.log(count+' same-footprint edits matched independent full arithmetic replay.');
