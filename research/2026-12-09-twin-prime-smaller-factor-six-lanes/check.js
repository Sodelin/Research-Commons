function replay(){

const mod=(a,p)=>((a%p)+p)%p;
const SEG=32768, LIMIT=10000000;
const sieved=new Uint8Array(Math.floor(Math.sqrt(LIMIT+1))+1),primes=[];
for(let p=2;p<sieved.length;p++)if(!sieved[p]){primes.push(p);for(let k=p*p;k<sieved.length;k+=p)sieved[k]=1;}
function run(X){
 let z=0;while((z+1)**3<=X+1)z++;
 const tab=[0,0,0,0],sq=[0,0],groups=[new Map(),new Map()];
 for(let lo=Math.ceil(X/2);lo<=X;lo+=SEG){
  const hi=Math.min(lo+SEG-1,X),n=hi-lo+1,block=new Uint8Array(n),id=[new Uint16Array(n),new Uint16Array(n)];
  const mark=(begin,r,p,fn)=>{for(let m=begin+mod(r-begin,p);m<=hi;m+=p)fn(m-lo);};
  for(const p of primes){if(p>z)break;mark(lo,1,p,i=>{block[i]=1});if(p!==2)mark(lo,-1,p,i=>{block[i]=1});}
  for(const p of primes){
   if(p<=z)continue;if(p*p>X+1)break;
   for(let s=0;s<2;s++){
    const r=s?-1:1;
    mark(Math.max(lo,p*p+r),r,p,i=>{if(block[i])return;
      if(id[s][i])throw Error("duplicate ID");
      id[s][i]=p;
      if(lo+i===p*p+r)sq[s]++;
      groups[s].set(p,(groups[s].get(p)??0)+1);
    });
   }
  }
  for(let i=0;i<n;i++)if(!block[i])tab[2*+(id[0][i]>0)+ +(id[1][i]>0)]++;
 }
 const R=tab.reduce((a,b)=>a+b,0),A=tab[2]+tab[3],B=tab[1]+tab[3];
 if(R-A-B!==tab[0]-tab[3]||sq[0])throw Error("invariant");
 return {X,z,R,A,B,tab,sq,groupSizes:groups.map(m=>m.size),gap:R-A-B};
}
return [1e4,1e5,1e6,2e6,1e7].map(run);
}
console.log(JSON.stringify(replay(),null,2));
