// ExactMesh wire: N epsNum epsDen rect2 defect width...
// No modules beyond the Node standard library. Match the checked u128 range.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';

const LIMIT=(1n<<128n)-1n;
const fail=(why)=>{ throw new Error(why); };
function plus(a,b){ if(b>LIMIT-a)fail('overflow'); return a+b; }
function times(a,b){ if(a!==0n&&b>LIMIT/a)fail('overflow'); return a*b; }
const ws=(c)=>c===32||(9<=c&&c<=13);

function exactMesh(bytes,requirePass=false){
  let i=0;
  function next(){
    while(i<bytes.length&&ws(bytes[i]))i++;
    if(i===bytes.length) return null;
    let n=0n;
    do {
      const c=bytes[i++];
      if(c<48||c>57) fail('bad-token');
      n=plus(times(n,10n),BigInt(c-48));
    } while(i<bytes.length&&!ws(bytes[i]));
    return n;
  }
  try {
    const head=Array.from({length:5},()=>next()??fail('missing-header'));
    const [n,en,ed,rectClaim,defectClaim]=head;
    if(n===0n||ed===0n)fail('denominator');
    let prefix=0n,rect=0n,defect=0n;
    for(let w=next();w!==null;w=next()){
      if(w===0n||w>n-prefix)fail('partition');
      rect=plus(rect,times(times(prefix,w),2n));
      defect=plus(defect,times(w,w));
      prefix=plus(prefix,w);
    }
    if(prefix!==n)fail('partition');
    if(rect!==rectClaim||defect!==defectClaim)fail('wrong-fields');
    const pass=times(ed,defect)<=times(times(en,n),n);
    return {message:pass?'VALID pass':'VALID fail',status:!pass&&requirePass?2:0};
  } catch(e) {
    return {message:'REJECT '+e.message,status:1};
  }
}

function selfTest(){
  const cases=[
    ['uneven, inclusive equality','6 7 18 22 14 1 2 3',false,'VALID pass',0],
    ['negative verdict is valid','6 1 3 22 14 1 2 3',false,'VALID fail',0],
    ['require positive verdict','6 1 3 22 14 1 2 3',true,'VALID fail',2],
    ['tampered rectangle','6 7 18 21 14 1 2 3',false,'REJECT wrong-fields',1],
    ['tampered defect','6 7 18 22 15 1 2 3',false,'REJECT wrong-fields',1],
    ['underspanning partition','6 7 18 22 14 1 2 2',false,'REJECT partition',1],
    ['overspanning partition','6 7 18 22 14 1 2 4',false,'REJECT partition',1],
    ['zero width','6 7 18 22 14 1 0 2 3',false,'REJECT partition',1],
    ['zero denominator','6 7 0 22 14 1 2 3',false,'REJECT denominator',1],
    ['no widths','6 7 18 22 14',false,'REJECT partition',1],
    ['short header','6 7 18 22',false,'REJECT missing-header',1],
    ['decimal only','6 7 1e2 22 14 1 2 3',false,'REJECT bad-token',1],
    ['token overflow',(LIMIT+1n)+' 1 1 0 1 1',false,'REJECT overflow',1],
    ['square overflow',LIMIT+' 1 1 0 0 '+LIMIT,false,'REJECT overflow',1],
    ['comparison overflow','6 7 '+LIMIT+' 22 14 1 2 3',false,'REJECT overflow',1],
  ];
  for(const [name,input,mode,message,status] of cases){
    assert.deepEqual(exactMesh(Buffer.from(input),mode),{message,status},name);
    console.log('PASS '+name+' -> '+message+' ('+status+')');
  }
  // Independent expected fields: defect from squares, rectangle via N²−defect.
  let count=0;
  function compositions(n,left,widths){
    if(left!==0n){
      for(let w=1n;w<=left;w++)compositions(n,left-w,[...widths,w]);
      return;
    }
    const d=widths.reduce((s,w)=>s+w*w,0n), r=n*n-d;
    const mk=(a,b)=>Buffer.from([n,a,b,r,d,...widths].join(' '));
    assert.equal(exactMesh(mk(d,n*n)).message,'VALID pass');
    assert.equal(exactMesh(mk(d-1n,n*n)).message,'VALID fail');
    count++;
  }
  for(let n=1n;n<=10n;n++) compositions(n,n,[]);
  console.log('PASS '+count+' generated positive partitions, equality and one-unit-under callback');
}

const args=process.argv.slice(2);
if(args.length===1&&args[0]==='--self-test') selfTest();
else if(args.length>1||(args.length===1&&args[0]!=='--require-pass')){
  console.log('REJECT usage');
  process.exitCode=1;
} else {
  let result;
  try { result=exactMesh(readFileSync(0),args.length===1); }
  catch { result={message:'REJECT input-io',status:1}; }
  console.log(result.message);
  process.exitCode=result.status;
}
