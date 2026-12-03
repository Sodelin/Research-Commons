const fs=require("node:fs"),{createHash}=require("node:crypto"),SHA=x=>createHash("sha256").update(x).digest("hex"), J=x=>SHA(JSON.stringify(x));
function replay(ids,from,to,emit=console.log) {
 const source="()=>{\nconst N=1<<14,F=N-1,pc=new Uint8Array(N);for(let i=1;i<N;i++)pc[i]=pc[i>>1]+(i&1);\nconst compat=(x,y)=>pc[x^y]>=4&&pc[x^y]<=10;\nconst deck=[];for(let x=0;x<N;x++){let t=pc[x&127];if(t>=2&&t<=3&&t===pc[x>>7])deck.push(x);}\nfunction collide(R){const M=new Map(),E=new Map();for(let x=0;x<N;x++)if(pc[x]===6){let key=0;for(let v of R)key=(key<<4)|pc[x&v];let A=M.get(key);if(A){for(let y of A){let u=x&~y,v=y&~x;if(u>v)[u,v]=[v,u];E.set((u<<14)|v,[u,v]);}A.push(x);}else M.set(key,[x]);}return [...E.values()];}\nconst pop=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return (((x+(x>>>4))&0xf0f0f0f)*0x1010101)>>>24;};\n const has=(w,i)=>(w.a[i>>5]>>>(i&31))&1;\nreturn R=>{\nconst start=Date.now(),r=pc[R[1]&127];if(R[1]!==129*((1<<r)-1))throw Error('bad prefix');\nconst E=collide(R),D=deck.filter(x=>R.every(y=>compat(x,y))),l=(D.length+31)>>5;\nconst W=E.map(([u,v])=>{let a=new Uint32Array(l),n=0;for(let i=0;i<D.length;i++)if(pc[D[i]&u]!==pc[D[i]&v]){a[i>>5]|=1<<(i&31);n++;}return {a,n,p:u,nv:v};}).sort((a,b)=>a.n-b.n);\nconst A=D.map(x=>{let a=new Uint32Array(l);for(let j=0;j<D.length;j++)if(compat(x,D[j]))a[j>>5]|=1<<(j&31);return a;});\nconst anc=W[0],M=new Uint32Array(l);\nif(!anc)return {completion:[],R,r};\nfunction canon(w,k,b){let lim=k>>5,m=k&31;for(let i=0;i<lim;i++)w[i]&=~b.a[i];w[lim]&=~(b.a[lim]&((1<<m)-1));}\nconst wa=new Int32Array(l),va=new Int32Array(l),QA=new Int32Array(W.length),wb=new Int32Array(l),vb=new Int32Array(l);\nlet counts=[0,0,0,0],wordOps=0,skipA=0,skipB=0;\nfunction make(K,extra){let g=new Map(),p=[];for(let i=0;i<14;i++){let t=i>=7?16:0;for(let j=1;j<5;j++)t|=(R[j]>>i&1)<<(j-1);for(let h of K)t=(t<<2)|((h.p>>i&1)+2*(h.nv>>i&1));if(extra>=0)t=(t<<1)|(extra>>i&1);if(g.has(t))p.push([(1<<i),(1<<g.get(t))]);g.set(t,i);}return p;}\nfunction canonRow(row,p){for(let [high,lo] of p)if((row&high)&&!(row&lo))return false;return true;}\nconst getA=make([anc],-1),prefB=Array.from({length:96},()=>[]);\nfor(let j=0;j<14;j++){let t=0;for(let i=0;i<5;i++)t|=((127^R[i])>>j&1)<<i;const c=anc.p>>j&1?1:anc.nv>>j&1?2:0;prefB[t*3+c].push(j);}\nconst active=prefB.map((z,i)=>z.length?i:-1).filter(i=>i>=0),aut=[],perms=[];\nfunction gen(L,V){if(!L.length){perms.push(V);return;}for(let i=0;i<L.length;i++)gen(L.filter((_,j)=>j!==i),[...V,L[i]]);}gen([0,1,2,3,4],[]);\nfor(let P of perms)if(P[0]===0)for(let f=0;f<32;f++)for(let flip=0;flip<=1;flip++){\nlet A=active.map(i=>{const t=i/3|0,q=i%3;return (f^P.reduce((s,j,b)=>s|((t>>j&1)<<b),0))*3+(q&&flip?3-q:q);});\nif(A.every((i,j)=>prefB[i].length===prefB[active[j]].length))aut.push(A);}\nconst deckB=prefB.map(L=>L.map(x=>1<<x).reduce((V,x)=>[...V,V.at(-1)|x],[0]));\nfunction groupCanon(row){if(!canonRow(row,getA))return false;let W=active.map(i=>pc[row&deckB[i].at(-1)]);for(let A of aut){let y=0;for(let i=0;i<A.length;i++)y|=deckB[A[i]][W[i]];if(y<row)return false;}return true;}\nfor(let a=0;a<D.length;a++)if(has(anc,a)){\nif(!groupCanon(D[a])){skipA++;continue;}counts[0]++;M.set(A[a]);canon(M,a,anc);\nlet nw=0,nq=0;for(let k=0;k<l;k++)if(M[k]){wa[nw]=k;va[nw++]=M[k];}\nlet got=-1,min=D.length+1;for(let q=0;q<W.length;q++)if(!has(W[q],a)){QA[nq++]=q;let n=0;const H=W[q].a;for(let j=0;j<nw;j++)n+=pop(va[j]&H[wa[j]]);if(n<min){min=n;got=q;if(!min)break;}}\nif(got<0)return {r,R,completion:[D[a]],counts};if(!min){counts[3]++;continue;}\nconst pick=W[got],getB=make([anc,pick],D[a]),Bgroups=new Uint16Array(576),BGcons=new Array(576),Bactive=[],Ba=[];\nfor(let i=0;i<active.length;i++)for(let j of prefB[active[i]]){const bit=D[a]>>j&1,c=pick.p>>j&1?1:pick.nv>>j&1?2:0,k=(active[i]*2+bit)*3+c;if(!Bgroups[k])Bactive.push([k,i,bit,c]);Bgroups[k]|=1<<j;}\nfor(let [k] of Bactive){let q=Bgroups[k],l=[0];while(q){let x=q&-q;q^=x;l.push(l.at(-1)|x);}BGcons[k]=l;}\nfor(let A of aut)for(let f=0;f<2;f++){let L=Bactive.map(([k,i,bit,c])=>(A[i]*2+bit)*3+(f&&c?3-c:c));if(L.every((k,i)=>pc[Bgroups[k]]===pc[Bgroups[Bactive[i][0]]]))Ba.push(L);}\nfunction canonB(x){if(!canonRow(x,getB))return false;if(Ba.length<=1)return true;let K=Bactive.map(([k])=>pc[Bgroups[k]&x]);for(let L of Ba){let w=0;for(let i=0;i<L.length;i++)w|=BGcons[L[i]][K[i]];if(w<x)return false;}return true;}\nfor(let j=0;j<nw;j++){const w=wa[j];let g=va[j]&pick.a[w];while(g){let h=g&-g,b=(w<<5)+31-Math.clz32(h);g^=h;if(!canonB(D[b])){skipB++;continue;}counts[1]++;\nlet nz=0,cut=b>>5,bm=(1<<(b&31))-1;const ab=A[b];\nfor(let k=0;k<nw;k++){const u=wa[k];let val=va[k]&ab[u];if(u<cut)val&=~pick.a[u];else if(u===cut)val&=~(pick.a[u]&bm);if(val){wb[nz]=u;vb[nz++]=val;}}\nfor(let k=0;k<nq&&nz;k++){const i=QA[k],W0=W[i];if(has(W0,b))continue;counts[2]++;wordOps+=nz;const H=W0.a;let zz=0;for(let id=0;id<nz;id++){let u=wb[id],v=vb[id]&H[u];if(v){wb[zz]=u;vb[zz++]=v;}}nz=zz;}\nif(nz){let c=(wb[0]<<5)+31-Math.clz32(vb[0]&-vb[0]);let Q=[...R,D[a],D[b],D[c]];if(collide(Q).length)throw Error('false');return {r,R,found:[D[a],D[b],D[c]],counts,wordOps};}\n}}\n}\nreturn {r,R,E:E.length,deck:D.length,minClause:anc.n,counts,none:true,wordOps,skipA,skipB,aut:aut.length,ms:Date.now()-start};\n};}",buildManifest=()=>{
const Pc=new Uint8Array(16384);for(let i=1;i<Pc.length;i++)Pc[i]=Pc[i>>1]+(i&1);
const V=(t,k)=>[1,...Array.from({length:k},(_,j)=>t>>j&1)], R3=Array.from({length:8},(_,t)=>V(t,3)), R4=Array.from({length:16},(_,t)=>V(t,4));
const group=(R)=>{let C=new Uint8Array(1<<R.length),H=new Uint8Array(C.length);for(let j=0;j<14;j++){let t=R.reduce((s,x,i)=>s|((x>>j&1)<<i),0);C[t]++;if(j<7)H[t]++;}return [C,H];};
function rank(A,p=101){let X=A.map(x=>x.slice()),k=0;if(!X.length)return 0;
for(let j=0;j<X[0].length&&k<X.length;j++){let r=k;while(r<X.length&&!X[r][j])r++;if(r===X.length)continue;[X[k],X[r]]=[X[r],X[k]];for(let i=k+1;i<X.length;i++){let u=X[i][j],v=X[k][j];for(let z=j;z<X[i].length;z++)X[i][z]=(X[i][z]*v-X[k][z]*u+p*p)%p;}k++;}return k;}
let cap=[-1,1,2,3,5,6,8,10,13];
const T3=Array.from({length:256},(_,s)=>rank(R3.filter((_,j)=>s>>j&1)));
function lower(R){let [C]=group(R);for(let s=1;s<256;s++)if(T3[s]<4&&C.reduce((n,c,j)=>n+((s>>j&1)?c:0),0)>cap[T3[s]+4])return false;return true;}
function next(R){let M=new Map();for(let x=0;x<14;x++){let key=[+(x>=7),...R.map(r=>(r>>x)&1)].join('');if(!M.has(key))M.set(key,[]);M.get(key).push(x);}
 let cells=[...M.entries()].sort().map(([k,L])=>[+k[0],L]),out=[];
 function dfs(i,a,b,q){if(i===cells.length){if(a===b&&a>=2&&a<=3&&R.every(r=>Pc[r^q]>=4&&Pc[r^q]<=10))out.push(q);return;}let [side,L]=cells[i];for(let k=0,v=q;k<=L.length;k++){if(a+(side===0?k:0)<=3&&b+(side===1?k:0)<=3)dfs(i+1,a+(side===0?k:0),b+(side===1?k:0),v);v|=1<<(L[k]??0);}}
 dfs(0,0,0,0);return out;}
function charts(r){let T=1<<(r-1);return [2,3].map(p=>{let f=new Uint8Array(1<<T);for(let k=1;k<p**r;k++){let A=[],h=k;for(let i=0;i<r;i++){A.push(h%p);h=Math.floor(h/p);}if(A.find(Boolean)!==1)continue;let m=0;for(let t=0;t<T;t++)if(V(t,r-1).reduce((s,x,i)=>s+x*A[i],0)%p===0)m|=1<<t;f[m]=1;}for(let i=0;i<T;i++)for(let s=f.length-1;s>=0;s--)if(f[s]&&(s>>i&1))f[s^(1<<i)]=1;return f;});}
const mods=[charts(4),charts(5)];
function modok(C){let [a,b]=mods[C.length===8?0:1],z=C.reduce((s,x,i)=>s|(x?1<<i:0),0);if(a[z]||b[z])return false;let L=[];
for(let i=0;i<C.length;i++)if(C[i]===2){let q=z^(1<<i);if(a[q]&&b[q])return false;}else if(C[i]===1)L.push(i);
for(let i=0;i<L.length;i++)for(let j=0;j<i;j++){let q=z^(1<<L[i])^(1<<L[j]);if(a[q]&&b[q])return false;}return true;}
const flats=[new Set(),new Set()];
function sub(i,L){let q=L.length;if(q>=3){let z=R4.reduce((s,x,i)=>s|(rank([...L,x])===q?1<<i:0),0);flats[q-3].add(z);}if(q===4)return;
for(let j=i;j<16;j++){let A=[...L,R4[j]];if(rank(A)===q+1)sub(j+1,A);}}
sub(0,[]);if(flats[0].size!==260||flats[1].size!==140)throw Error('flats');
const K=C=>String.fromCharCode(...C), rkCache=new Map();
function rankok(C){let k=K(C),f=rkCache.get(k);if(f!==undefined)return f;
let W=[...C].sort((a,b)=>b-a),good=W[0]<=5&&W[0]+W[1]<=6;
if(good)for(let i=0;i<2&&good;i++)for(let z of flats[i])if(C.reduce((s,n,j)=>s+((z>>j&1)?n:0),0)>8+2*i){good=false;break;}
rkCache.set(k,good);return good;}
function perms(R){if(!R.length)return [[]];return R.flatMap((x,i)=>perms(R.filter((_,j)=>j!==i)).map(y=>[x,...y]));}const P=perms([0,1,2,3,4]);
const old=new Set();
function orbit(W){for(let p of P)for(let u=0;u<16;u++){let C=new Uint8Array(16);for(let t of W){let v=u,t1=t<<1;for(let i=1;i<5;i++)v^=(((t1>>p[0])^(t1>>p[i]))&1)<<(i-1);C[v]++;}old.add(K(C));}}
orbit([0,1,1,2,4,4,4,6,8,8,9,10,12,15]);for(let a=0;a<16;a++){let b=a^7;if(a<b)orbit([1,1,1,2,4,4,4,6,8,8,10,12,a,b]);}
const D=Array.from({length:6},()=>new Map());for(let m=1;m<256;m++){let n=Pc[m];if(n<2||n>5)continue;const A=Array.from({length:8},(_,x)=>x).filter(x=>m>>x&1).map(x=>(x&1)+32*(x>>1&1)+1024*(x>>2&1));let Q=new Set(),bad=false;
function ds(i,p,z,k){if(i===n){if(!k||p!==0)return;if(z===0){bad=true;return;}Q.add(z);return;}ds(i+1,p,z,k);ds(i+1,p+1,z+A[i],k+1);ds(i+1,p-1,z-A[i],k+1);}ds(0,0,0,0);
if(!bad){let U=[0,...[...Q].sort((a,b)=>a-b)];D[n].set(U.join(),U);}}
const packCache=new Map();function pack(C){let A=[...C].filter(x=>x>=2).sort((a,b)=>b-a),key=A.join(),u=packCache.get(key);if(u!==undefined)return u;
function go(i,S){if(i===A.length)return true;for(let Q of D[A[i]].values()){if(Q.some(x=>x&&S.has(x)))continue;let T=new Set();for(let x of Q)for(let y of S)T.add(x+y);if(go(i+1,T))return true;}return false;}
u=go(0,new Set([0]));packCache.set(key,u);return u;}
let rect=[],e=x=>(x&1)+4*(x>>1&1)+16*(x>>2&1)+64*(x>>3&1);
for(let a=0;a<16;a++)for(let b=a+1;b<16;b++)for(let c=b+1;c<16;c++)for(let d=c+1;d<16;d++)if(e(a)+e(b)===e(c)+e(d)||e(a)+e(c)===e(b)+e(d)||e(a)+e(d)===e(b)+e(c))rect.push((1<<a)|(1<<b)|(1<<c)|(1<<d));
const mark=new Uint8Array(65536);for(let m=1;m<65536;m++)if((Pc[m&16383]+(m>>14&1)+(m>>15&1))>=5)mark[m]=rect.some(z=>(m&z)===z);
const T=P.map(A=>({A,M:Uint8Array.from({length:32},(_,x)=>A.reduce((s,i,j)=>s|((x>>i&1)<<j),0))})), mem=new Map();
function canon(C,H){let V=Uint8Array.from({length:32},(_,i)=>i<16?C[i]-H[i]:H[(i-16)^15]),id=K(V),f=mem.get(id);if(f!==undefined)return f;
let U=Array(5).fill(0),active=[],max=0,O=[];for(let i=0;i<32;i++)if(V[i]){active.push(i);if(V[i]>max){max=V[i];O=[i];}else if(V[i]===max)O.push(i);}
for(let i=0;i<5;i++)for(let j=0;j<i;j++){let z=0;for(let t of active)if(((t>>i)^(t>>j))&1)z+=V[t];let w=Math.min(z,14-z);U[i]+=w;U[j]+=w;}
let best=null,tmp=new Uint8Array(32);for(let {A,M} of T)if(A.every((x,i)=>!i||U[A[i-1]]<=U[x]))for(let o of O){tmp.fill(0);for(let t of active)tmp[M[t^o]]=V[t];let x=K(tmp);if(best===null||x>best)best=x;}
mem.set(id,best);return best;}
let G=new Map(),counts=[];for(let r=2;r<=3;r++){let [c,d]=[0,0],r1=129*((1<<r)-1);
let r2s=next([r1]).filter(r2=>{let c=[0,0,0,0];for(let j=0;j<14;j++)if(r2>>j&1)c[(j>=7?2:0)+((r1>>j)&1)]++;return c[0]<c[2]||(c[0]===c[2]&&c[1]<=c[3]);});
for(let r2 of r2s)for(let r3 of next([r1,r2]))if(lower([r1,r2,r3])&&modok(group([r1,r2,r3])[0]))for(let r4 of next([r1,r2,r3])){
let R=[r1,r2,r3,r4],[C,H]=group(R);if(!modok(C)||!rankok(C))continue;c++;let m=C.reduce((s,n,j)=>s|(n>=2?1<<j:0),0);
if(old.has(K(C))||!pack(C)||mark[m])continue;d++;let key=canon(C,H),g=G.get(key)??[0,0,[0,...R]];g[r-2]++;G.set(key,g);
}counts.push([c,d]);}
let manifest=[...G].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0).map(([key,[a,b,R]])=>[[...key].map(x=>x.charCodeAt(0)),a,b,R]);return {counts,manifest};
};
 if(SHA(source)!=="340805a578a4e9a2cfee5f27051f36b53d9c57e62a11df4daaf413810ab6eb0a"||J(ids)!=="d6aa832ff98b249e163045ff2b5da43d59e5c6d4f2d4245597ed58e3d3d915c7"||ids.length!==2940||new Set(ids).size!==2940||!Number.isSafeInteger(from)||!Number.isSafeInteger(to)||from<0||to>ids.length||from>=to)throw Error("source/IDs/slice");
 const t0=Date.now(),M=buildManifest().manifest;
 if(J(M)!=="c288a201bcc24e6501a1f797af516f7885e4545083bb613c488696a5b9967806")throw Error("manifest");
 const A=ids.slice(from,to).map(id=>[id,M[id][1],M[id][2],M[id][3]]), R=eval(source)(), rows=[];
 emit(JSON.stringify({begin:true,from,to,node:process.version,arch:process.arch,setupMs:Date.now()-t0,source:SHA(source),manifest:J(M),inputSHA:J(A)}));
 const t=Date.now();
 for(const [id,w2,w3,P] of A){const q=R(P);if(!q.none||JSON.stringify(q.R)!==JSON.stringify(P)){emit(JSON.stringify({abstain:true,id,q}));throw Error("unknown/positive; not completion");}const row=[id,w2,w3,q.E,q.deck,q.minClause,...q.counts,q.wordOps,q.skipA,q.skipB,q.aut];rows.push(row);emit(JSON.stringify({row}));}
 emit(JSON.stringify({end:true,from,to,count:rows.length,wallMs:Date.now()-t,rowDigest:J(rows)}));
}
if(require.main===module) {
 if(process.argv.length!==5)throw Error("usage: node replay.cjs direct-ids.json FROM TO");
 replay(JSON.parse(fs.readFileSync(process.argv[2],"utf8")),Number(process.argv[3]),Number(process.argv[4]));
}
module.exports={replay};
