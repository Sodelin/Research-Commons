// Exact all-secants-in-one-short-window checker, sorted integer coordinate grid.
export function check(x, y, maxSpan, epsilonNum, epsilonDen) {
  if (typeof maxSpan !== "bigint" || typeof epsilonNum !== "bigint" ||
      typeof epsilonDen !== "bigint" || maxSpan < 0n || epsilonNum < 0n ||
      epsilonDen <= 0n || !Array.isArray(x) || !Array.isArray(y) ||
      x.length !== y.length || x.some(t => typeof t !== "bigint") ||
      y.some(t => typeof t !== "bigint")) throw new TypeError("invalid grid or tolerance");
  for (let i=1;i<x.length;i++) if(x[i]<=x[i-1]) throw new RangeError("unordered grid");
  const min=[], max=[];
  let minHead=0, maxHead=0;
  const compare=(a,b)=>a.num*b.den-b.num*a.den;
  for (let i=0;i+1<x.length;i++) {
    const edge={i,num:y[i+1]-y[i],den:x[i+1]-x[i]};
    while(minHead<min.length&&x[i+1]-x[min[minHead].i]>maxSpan) minHead++;
    while(maxHead<max.length&&x[i+1]-x[max[maxHead].i]>maxSpan) maxHead++;
    if(edge.den>maxSpan) continue;
    while(minHead<min.length&&compare(min.at(-1),edge)>=0n) min.pop();
    while(maxHead<max.length&&compare(max.at(-1),edge)<=0n) max.pop();
    min.push(edge); max.push(edge);
    const lo=min[minHead], hi=max[maxHead];
    if(epsilonDen*compare(hi,lo)>epsilonNum*hi.den*lo.den) {
      return {ok:false,lowEdge:lo.i,highEdge:hi.i};
    }
  }
  return {ok:true};
}
