function certificate(){

function calc(s){const kid=[[0,0,1],Array(8).fill(0)],phase=[[2,2],[0,1],[1,0]];
 function W(xs){for(let i=0;i<s;i++)xs=xs.flatMap(x=>kid[x]);return xs;}
 const X=W([0,1]),Y=W([1,0]),ans=[];
 for(const sg of [-1,1]){
  const D=new Map();let a=0,b=0,c=0,d=0,i=0,j=0,events=0;
  const cmp=(a,b,c,d)=>a+2*b-c-2*d||sg*(b-d);
  while(i<X.length&&j<Y.length){const u=X[i],v=Y[j],A=a+(u===0),B=b+(u===1),C=c+(v===0),G=d+(v===1),stop=cmp(A,B,C,G),start=cmp(a,b,c,d), l0=(stop<=0?A:C)-(start>=0?a:c),l1=(stop<=0?B:G)-(start>=0?b:d);if(cmp(l0,l1,0,0)<=0)throw Error("nonpositive");const x=c-a,y=d-b;
   if(u!==v||x!==0||y!==0){const key=[u,v,x,y].join();let F=D.get(key);if(!F){F=[l0,l1,...phase.map(()=>[0,0,0])];D.set(key,F);}
    if(F[0]!==l0||F[1]!==l1)throw Error("length");for(let t=0;t<3;t++){const [pa,pb]=phase[t];F[t+2][(a*pa+b*pb)%3]++;}}
   if(stop<=0){a=A;b=B;i++;}if(stop>=0){c=C;d=G;j++;}events++;
  }
  for(let t=0;t<3;t++){let AA=0,BB=0;for(const [l,m,...p] of D.values()){const [a,b,c]=p[t],n=(a-b)**2+(b-c)*(a-c);let z=Math.floor(Math.sqrt(n));if(z*z<n)z++;if(z*z<n||z>0&&(z-1)**2>=n)throw Error("ceil");
   AA+=l*z;BB+=m*z;}
   ans.push([sg,t,AA,BB]);}
  if(a!==c||b!==d)throw Error("ends");
  if(s===9&&(D.size!==2176||a!==524800||b!==130816))throw Error("cohort");
  if(sg===1)return {s,A:a,B:b,distinct:D.size,events,ans};
 }
}
return [8,9,10].map(calc);
}
const out=certificate();
for(const r of out.filter(r=>r.s>=9)){const M=r.s===9?180n:320n,K=1n<<BigInt(r.s+11);if(2n*BigInt(r.B)>=K)throw Error('lex order bound');let margin=null;for(const [sign,t,u,v] of r.ans)for(const x of [2n*K-1n,2n*K+1n]){const z=(BigInt(r.A)*K+BigInt(r.B)*x)-M*(BigInt(u)*K+BigInt(v)*x);if(z<=0n)throw Error('failed bound');if(margin===null||z<margin)margin=z;}console.log(r,'multiplier',M.toString(),'margin',margin.toString());}
