function main(){

const kids=[[0,0,1],Array(8).fill(0)], E=[[0,1],[2,3,4,5,6,7,8,9]];
const L=[[2,8]],P=[null];for(let t=1;t<=20;t++){const p=kids.map(ch=>{let x=0;return ch.map(c=>{const z=x;x+=L[t-1][c];return z})});P.push(p);L.push(kids.map(ch=>ch.reduce((n,c)=>n+L[t-1][c],0)))}
const S=(w,t)=>{for(let i=0;i<t;i++)w=w.flatMap(c=>kids[c]);return w}, mod=(n,q)=>((n%q)+q)%q;
function run(k,s,q){const t=k-s,memo=Array.from({length:t+1},()=>new Map());
 function J(l,u,v,d){if(d>=L[l][u]||-d>=L[l][v])return null;if(d%2**(l+1)!==0)throw Error('lattice');const key=[u,v,d].join();let a=memo[l].get(key);if(a)return a;a=Array(q).fill(0);memo[l].set(key,a);
 if(l===0){for(let i=Math.max(0,d);i<Math.min(E[u].length,d+E[v].length);i++)if(E[u][i]!==E[v][i-d])a[i%q]++;return a;}
 for(let i=0;i<kids[u].length;i++)for(let j=0;j<kids[v].length;j++){const x=P[l][u][i],y=P[l][v][j],b=J(l-1,kids[u][i],kids[v][j],d+y-x);if(b)for(let r=0;r<q;r++)a[(r+x)%q]+=b[r];}return a;
 }
 const A=S([0,1],s),B=S([1,0],s),H=Array(q).fill(0);let x=0,y=0,i=0,j=0,n=0;
 while(i<A.length&&j<B.length){const u=A[i],v=B[j],a=J(t,u,v,y-x),z=Math.min(x+L[t][u],y+L[t][v]);if(!a)throw Error('no overlap');for(let r=0;r<q;r++)H[(x+r)%q]+=a[r];if(x+L[t][u]===z){x=z;i++;}if(y+L[t][v]===z){y=z;j++;}n++}
 return {N:x,top:n,states:memo.map(a=>a.size).reduce((x,y)=>x+y),H};
}
let cells=0,o=[];
for(let k=0;k<=8;k++)for(const q of [1,2,3,5,8,11]){const r=run(k,Math.floor(k/3),q);
const A=S([0,1],k).flatMap(c=>E[c]),B=S([1,0],k).flatMap(c=>E[c]),H=Array(q).fill(0);
for(let i=0;i<A.length;i++)if(A[i]!==B[i])H[i%q]++;
if(H.join()!==r.H.join())throw Error([k,q,r,H]);cells+=q;}
for(const k of [9,12,15,18]){let s=Math.floor(k/3);const a=run(k,s,3),b=run(k,s+1,3);if(a.H.join()!==b.H.join())throw Error(k);o.push({k,...a,alternate:[b.top,b.states]});}
return {cells,o};

}
console.log(JSON.stringify(main(), null, 2));
