import {readFileSync} from "node:fs";
const fields=readFileSync(0,"utf8").trim().split(/\s+/u);
if (fields.length!==4 || !fields.every(x=>/^(?:0|1[01]*)$/u.test(x))) {
  console.log("MALFORMED BINARY"); process.exitCode=2;
} else {
  const [n,d,q,r]=fields.map(x=>BigInt("0b"+x));
  const pass=d>0n && d*q+r===n && r<d;
  console.log((pass?"VALID ":"INVALID ")+[n,d,q,r].join(" "));
  if (!pass) process.exitCode=1;
}
