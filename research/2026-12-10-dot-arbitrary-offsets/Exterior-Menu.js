function gcd(a,b){return b?gcd(b,a%b):a;}
function construct(d,t,k,shift){
 const g=gcd(d,t),q=d/g,H=(t-2*d)/g;
 if(q<2||H<1||k<2)throw Error("scope");
 const rows=[],modSheet=H%2===0?2:1; let r=0;
 const edge=(a,b)=>{rows.push([r,a,b]);r+=a-b;};
 for(let lap=0;lap<k;lap++)for(let j=0;j<q;j++){
  if(j===1&&((lap===0)===(H%2===0)))edge(d,0);
  if(lap===0&&j===modSheet&&(shift!==0||H===1)){
    if(shift>0){for(let i=0;i<2*shift-1;i++)edge(2*d,d);}
    else for(let i=0;i<-2*shift;i++)edge(d,0);
  }
  let b=2*d;
  if(lap===0&&j+1===modSheet&&(shift!==0||H===1))b=shift>0?d:0;
  if(lap===k-1&&j===q-1)b=d;
  edge(t,b);
 }
 if(r<=0||r%(2*d)!==0)throw Error("descent");
 while(r>0)edge(0,2*d);
 return rows;
}
function ck(rows,d,t){
 const rv=new Set,cv=new Set,vals=[0,d,2*d,t],p=[0,0,0,0];
 for(const [r,a,b] of rows){if(rv.has(r)||cv.has(r+a)||a===b)throw Error("collision");
 rv.add(r);cv.add(r+a);p[vals.indexOf(a)]++;p[vals.indexOf(b)]--;}
 if(p.reduce((a,b)=>a+b)!==0||p.reduce((a,b,j)=>a+b*vals[j],0)!==0)throw Error("balance");
 return p;
}
let n=0;
for(let d=2;d<=18;d++)for(let t=2*d+1;t<=4*d+7;t++){
 const g=gcd(d,t),q=d/g,H=(t-2*d)/g;if(q<2||H<1)continue;
 for(let k=2;k<=8;k++){
  const [x0,,,y0]=ck(construct(d,t,k,0),d,t);if(y0!==k*q)throw Error("transverse");
  for(let j=-6;j<=6;j++){const [x,,,y]=ck(construct(d,t,k,j),d,t);if(x!==x0+j||y!==y0)throw Error("profile");n++;}
 }
}
console.log(n+" cycles verified");
