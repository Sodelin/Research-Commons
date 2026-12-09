function main(){

function kit(p,c,kmax,D) {
 const kids=[Array(p-c).fill(0).concat(1),Array(p*c).fill(0)], E=[Array.from({length:p-c},(_,i)=>i),Array.from({length:p*c},(_,i)=>p-c+i)],m=E[0].length+E[1].length;
 const mod=(a,d)=>((a%d)+d)%d;
 const L=[[E[0].length,E[1].length]],P=[null],H=[E.map(A=>{const z=Array.from({length:D},()=>Array(m).fill(0n));A.forEach((u,i)=>z[i%D][u]++);return z})];
 for(let j=1;j<=kmax;j++){const pos=[],len=[],hh=[];
  for(const child of kids){let x=0,y=[],v=Array.from({length:D},()=>Array(m).fill(0n));for(const u of child){y.push(x);for(let r=0;r<D;r++)for(let a=0;a<m;a++)v[(r+x)%D][a]+=H[j-1][u][r][a];x+=L[j-1][u];}pos.push(y);len.push(x);hh.push(v);}
  L.push(len);P.push(pos);H.push(hh);
 }
 const W=(xs,k)=>{for(let t=0;t<k;t++)xs=xs.flatMap(u=>kids[u]);return xs.flatMap(x=>E[x]);};
 function calc(k,C,r){const tab=Array.from({length:k+1},()=>new Map());let queries=0;const inv=mod(r-C,D);
 function run(j,u,v,d){const a=L[j][u],b=L[j][v],R=mod(d+inv,D);if(d<1-b)return 0n;if(d>=a-1){queries++;let s=0n;const A=H[j][u],B=H[j][v];for(let i=0;i<D;i++){const z=B[mod(i-R,D)],tot=z.reduce((x,y)=>x+y,0n);for(let e=0;e<m;e++)s+=A[i][e]*(tot-z[e]);}return s;}
 const key=[u,v,d].join(),cache=tab[j];if(cache.has(key))return cache.get(key);let s=0n;
 if(!j){for(let i=0;i<a;i++)for(let k=0;k<b;k++)if(i-k<=d&&mod(i-k,D)===R&&E[u][i]!==E[v][k])s++;}
 else for(let i=0;i<kids[u].length;i++)for(let k=0;k<kids[v].length;k++)s+=run(j-1,kids[u][i],kids[v][k],d-P[j][u][i]+P[j][v][k]);
 cache.set(key,s);return s;
 }
 let s=0n,x=0;for(const u of [0,1]){let y=0;for(const v of [1,0]){s+=run(k,u,v,C-x+y);y+=L[k][v];}x+=L[k][u];}
 return {s,states:tab.reduce((x,y)=>x+y.size,0),queries,N:x};
 }
 function literal(k,a,b,r){const A=W([0,1],k),B=W([1,0],k);let z=0n;for(let i=0;i<A.length;i++)for(let j=Math.max(0,i-b);j<=Math.min(B.length-1,i-a);j++)if(mod(i-j,D)===r&&A[i]!==B[j])z++;return z;}
 return {calc,literal};
}
let tests=0,out=[];
for(const [p,c,max,last] of [[4,2,3,21],[3,2,3,19],[6,3,2,12]])for(const D of [1,2,3,5]){
 const a=kit(p,c,last,D);
 for(let k=0;k<=max;k++)for(const [l,h] of [[0,0],[-5,12],[-19,-1],[0,999999]])for(let r=0;r<D;r++){
   const v=a.calc(k,h,r).s-a.calc(k,l-1,r).s;if(v!==a.literal(k,l,h,r))throw Error([p,c,k,D,l,h,r]);tests++;
 }
 if(D===5){
 const r=2,lo=-231,hi=159;const x=a.calc(last,hi,r),y=a.calc(last,lo-1,r);
 out.push({p,c,last,N:x.N,H:(x.s-y.s).toString(),states:[x.states,y.states],queries:[x.queries,y.queries]});}
}
return {tests,out};
}
console.log(JSON.stringify(main(),null,2));
