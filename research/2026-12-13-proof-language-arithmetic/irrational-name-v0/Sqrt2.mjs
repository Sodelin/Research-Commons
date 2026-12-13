// Run with Node. No nonstandard modules.
// Verify stdin "depth a p"; denominator is 2^depth, requested width <= 2^-p.
// --cube verifies the width of the t^3/3 image; --bounds prints exact bounds.
// --generate depth p writes a fresh wire record (it may be deliberately coarse).
import { readSync } from 'node:fs';
import assert from 'node:assert/strict';

const MAX_EXP = 4096n;
const MAX_INPUT = 20000;
const notDigit = /[^0-9]/;
const asciiWs = /[\x09-\x0d\x20]+/;

function nat(token) {
  if (token.length > MAX_INPUT) throw new Error('resource-limit');
  if (token.length===0 || notDigit.test(token)) throw new Error('bad-token');
  return BigInt(token);
}
function size(n) {
  if(n > MAX_EXP) throw new Error('resource-limit');
  return n;
}
function readInput() {
  const b=Buffer.alloc(MAX_INPUT+1);
  let n=0;
  while(n<b.length){
    const m=readSync(0,b,n,b.length-n,null);
    if(m===0) return b.subarray(0,n).toString('utf8');
    n+=m;
  }
  throw new Error('resource-limit');
}
function parseWire(input) {
  const ts=input.split(asciiWs).filter((t)=>t!=='');
  if(ts.length!==3) throw new Error('field-count');
  const [j,a,p]=ts.map(nat);
  return [size(j),a,size(p)];
}
function square(x){ return x*x; }
function cube(x){ return x*x*x; }

function verify(j,a,p,forCube=false) {
  const d=1n<<j;
  if (a<d || a>=2n*d) return null; // reject oversized claims before squaring
  const threshold=2n*square(d);
  if (square(a)>threshold || threshold>=square(a+1n)) return null;
  if(!forCube) return {pass:j>=p,lo:a,hi:a+1n,den:d};
  const w=3n*square(a)+3n*a+1n;
  const den=3n*cube(d), lo=cube(a);
  return {pass:(w<<p)<=den,lo,hi:lo+w,den};
}
function generate(j) {
  let a=1n,t=2n;
  for(let n=0n;n<j;n++){
    t<<=2n;
    const mid=2n*a+1n;
    a=square(mid)<=t?mid:mid-1n;
  }
  return a;
}
function verdict(input,forCube,requirePass,showBounds) {
  try {
    const v=verify(...parseWire(input),forCube);
    if(v===null) return {message:'INVALID bracket',status:1};
    const bounds=showBounds ? '\nLOW '+v.lo+'/'+v.den+' HIGH '+v.hi+'/'+v.den : '';
    return {message:(v.pass?'ACCURATE':'COARSE')+bounds, status:!v.pass&&requirePass?2:0};
  } catch(e) {
    return {message:'INVALID '+e.message,status:1};
  }
}

function selfTest(){
  const table=[
    ['0 1 0',false,false,'ACCURATE',0],
    ['0 1 0',true,false,'COARSE',0],
    ['3 11 3',false,false,'ACCURATE',0],
    ['3 11 3',true,true,'COARSE',2],
    ['3 11 1',true,false,'ACCURATE',0],
    ['6 90 6',false,false,'ACCURATE',0],
    ['6 90 7',false,true,'COARSE',2],
    ['7 181 6',true,false,'COARSE',0],
    ['8 362 6',true,false,'ACCURATE',0],
    ['6 89 1',false,false,'INVALID bracket',1],
    ['6 91 1',false,false,'INVALID bracket',1],
    ['0 0 0',false,false,'INVALID bracket',1],
    ['0 2 0',false,false,'INVALID bracket',1],
    ['-1 1 0',false,false,'INVALID bad-token',1],
    ['2 +5 0',false,false,'INVALID bad-token',1],
    ['2 5 0 0',false,false,'INVALID field-count',1],
    ['4097 1 0',false,false,'INVALID resource-limit',1],
    ['0 1 4097',true,false,'INVALID resource-limit',1],
  ];
  for(const [input,mode,req,message,status] of table) {
    assert.deepEqual(verdict(input,mode,req,false),{message,status},input);
    console.log('PASS '+JSON.stringify(input)+(mode?' cube':' endpoint')+' -> '+message+' ('+status+')');
  }
  assert.deepEqual(verdict('3 11 1',true,false,true),{message:'ACCURATE\nLOW 1331/1536 HIGH 1728/1536',status:0});
  // Independent global binary search at fixed depth; not the generator's doubling.
  function fixedDepth(j){
    const d=1n<<j,t=2n*square(d);
    let l=d,h=2n*d;
    while(h-l>1n){
      const m=(l+h)>>1n;
      if(square(m)<=t)l=m;else h=m;
    }
    return l;
  }
  let old=0n;
  for(let j=0n;j<=256n;j++){
    const a=generate(j),e=verify(j,a,j);
    assert.equal(a,fixedDepth(j)); assert.equal(e.pass,true);
    if(j>0n) assert.ok(2n*old<=a&&a+1n<=2n*(old+1n));
    old=a;
    if(j>=2n) assert.equal(verify(j,a,j-2n,true).pass,true);
  }
  const j=MAX_EXP,a=generate(j);
  assert.equal(a,fixedDepth(j));
  assert.equal(verify(j,a,j-2n,true).pass,true);
  console.log('PASS 257 nested depths plus maximum supported exponent; independent fixed-depth search agrees');
}
const args=process.argv.slice(2);
if(args.length===1&&args[0]==='--self-test') selfTest();
else if(args.length===3&&args[0]==='--generate'){
  try{
    const j=size(nat(args[1])),p=size(nat(args[2]));
    console.log(j+' '+generate(j)+' '+p);
  }catch(e){
    console.log('INVALID '+e.message);process.exitCode=1;
  }
}else{
  const flags=new Set(args);
  if(args.length!==flags.size||args.some((x)=>!['--cube','--bounds','--require-pass'].includes(x))){
    console.log('INVALID usage');process.exitCode=1;
  }else{
    let out;
    try{out=verdict(readInput(),flags.has('--cube'),flags.has('--require-pass'),flags.has('--bounds'));}
    catch(e){out={message:'INVALID '+(e.message==='resource-limit'?e.message:'input-io'),status:1};}
    console.log(out.message);process.exitCode=out.status;
  }
}
