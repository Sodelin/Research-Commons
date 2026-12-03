const fs=require("node:fs"),crypto=require("node:crypto"),sha=x=>crypto.createHash("sha256").update(JSON.stringify(x)).digest("hex");
const [idsFile,slicesFile,...logs]=process.argv.slice(2);if(!logs.length)throw Error("usage: node verify-terminal-log.cjs DIRECT-IDS.json TERMINAL-SLICES.json run.jsonl [run2.jsonl ...]");
const ids=JSON.parse(fs.readFileSync(idsFile,"utf8")),slices=JSON.parse(fs.readFileSync(slicesFile,"utf8")), rows=Array(ids.length);
if(ids.length!==2940||sha(ids)!=="d6aa832ff98b249e163045ff2b5da43d59e5c6d4f2d4245597ed58e3d3d915c7")throw Error("ids");
for(const log of logs){let s=null;for(const line of fs.readFileSync(log,"utf8").split(/\r?\n/).filter(Boolean)){const o=JSON.parse(line);
if(o.begin){if(s||o.source!=="340805a578a4e9a2cfee5f27051f36b53d9c57e62a11df4daaf413810ab6eb0a"||o.manifest!=="c288a201bcc24e6501a1f797af516f7885e4545083bb613c488696a5b9967806"||![o.from,o.to].every(Number.isSafeInteger)||!(0<=o.from&&o.from<o.to&&o.to<=ids.length))throw Error("begin");s={from:o.from,to:o.to,part:[]};}
else if(o.row){if(!s)throw Error("unframed row");const i=s.from+s.part.length;if(i>=s.to||rows[i]||o.row[0]!==ids[i]||o.row[9]!==0)throw Error("row/overlap "+i);s.part.push(o.row);}
else if(o.end){if(!s||o.from!==s.from||o.to!==s.to||s.part.length!==s.to-s.from||o.count!==s.part.length||sha(s.part)!==o.rowDigest)throw Error("end");s.part.forEach((r,i)=>rows[s.from+i]=r);s=null;}else throw Error("unknown or abstain");}
if(s)throw Error("unclosed chunk");}
if(rows.filter(Boolean).length!==ids.length)throw Error("incomplete coverage");let begin=0;for(const {from,to,stable} of slices){if(from!==begin||to<=from||to>ids.length||sha(rows.slice(from,to))!==stable)throw Error("historical row digest "+from);begin=to;}
if(begin!==ids.length)throw Error("incomplete reference slices");
console.log(JSON.stringify({complete:true,rows:rows.length,referenceSlices:slices.length,joinedDigest:sha(rows)}));
