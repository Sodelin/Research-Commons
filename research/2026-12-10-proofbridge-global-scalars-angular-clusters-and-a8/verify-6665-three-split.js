"use strict";
function seq(n,k){
 const out=[];function f(p=[],r=[...Array(n).keys()]){if(p.length===k){out.push(p);return;}for(let j=0;j<r.length;j++)f([...p,r[j]],r.filter((_,i)=>i!==j));}f();return out;
}

function run(nx,nb,tn,td){
 const v=26,sl=[[td,0],[0,td],[td,td],[td,tn]],goal=seq(nb,3).filter(p=>p.every((q,i)=>q!==i)),P=seq(nx-1,nx-1),Q=seq(nb-2,nb-2),
 W=[...Array(nx).fill([1,0]),...Array(nb-2).fill([1,1]),...Array(nx).fill([-1,0]),...Array(nb).fill([-1,-1]),[0,1],[2,1]],
 pos=i=>i<5||i>=12,
 E=(i,j,[a,b])=>{const R=Array(v).fill(0);if(i<13){R[2*i]+=a;R[2*i+1]+=b;}if(j<13){R[2*j]-=a;R[2*j+1]-=b;}return R;};
 function views(i,j){
  const xl=[...Array(nx).keys()].filter(x=>x!==i),bl=[...Array(nb).keys()].filter(x=>x!==i&&x!==j),ret=[];
  for(const p of P)for(const q of Q){
   const B=[[12,i,5+nx+i],[13,5+i,5+nx+j],...xl.map((x,k)=>[x,5+xl[p[k]]]),...bl.map((_,k)=>[nx+k,5+nx+bl[q[k]]])];
   let mask=0n,R=[];for(const G of B)for(let k=0;k<G.length;k++)for(let l=0;l<k;l++){let a=Math.min(G[k],G[l]),b=Math.max(G[k],G[l]);mask|=1n<<BigInt(a*14+b);if(l===0)R.push(E(G[k],G[0],sl[i]));}
   ret.push({B,mask,R});
  }return ret;
 }
 const bits=Array.from({length:14},(_,i)=>Array.from({length:14},(_,j)=>1n<<BigInt(14*Math.min(i,j)+Math.max(i,j))));
 const T=[0,0,0,0,0,0,0,0],saves=[];
 function last(used,handle){
 function walk(r,p,ratio){
 if(!r.length){if(p.length===5)handle(p,ratio);return;}
 if(r.length<2*(5-p.length)||r.length>6*(5-p.length))return;
 const u=r[0];
 for(let k=2;k<=Math.min(6,r.length-2*(4-p.length));k++){
 function sub(A,j,a,b,sides){
  if(A.length===k){
   if(sides!==3)return;let rr=ratio;
   if(a||b){if(!a||!b||a*b>=0)return;let num=Math.abs(a),den=Math.abs(b);if(rr&&rr[0]*den!==rr[1]*num)return;rr=[num,den];}
   walk(r.filter(x=>!A.includes(x)),[...p,A],rr);return;
  }
  for(let i=j;i<r.length;i++){const x=r[i];if(A.some(y=>bits[x][y]&used))continue;const [w,v]=W[x];sub([...A,x],i+1,a+w,b+v,sides|(pos(x)?1:2));}
 }sub([u],1,...W[u],pos(u)?1:2);
 }
 }walk([...Array(14).keys()],[],null);
 }
 for(const t of goal){const L=t.map((j,i)=>views(i,j));
 for(const a of L[0]){const A=null;
 for(const b of L[1]){if(a.mask&b.mask)continue;T[0]++;const B=null;
 for(const c of L[2]){if((a.mask|b.mask)&c.mask)continue;T[1]++;const C=null;
  last(a.mask|b.mask|c.mask,(blocks,ratio)=>{
   T[3]++; if(saves.length<2)saves.push({blocks,ratio});
  });
 }}}}
 if(T[1]!== (nx===4?92:96)||T[2]!==0||T[3]!==0)throw Error(JSON.stringify({nx,nb,T,saves}));
 console.log(JSON.stringify({nx,nb,tn,td,T,saves}));
}
for(const [x,b] of [[4,3],[3,4]])run(x,b,5,1);
