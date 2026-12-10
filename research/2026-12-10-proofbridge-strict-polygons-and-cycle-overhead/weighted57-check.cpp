#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
struct View{vector<pair<int,int>> blocks;U cross;int f,g,fs,gs;};
void part(int m,int cap,vector<int> curr,vector<vector<int>>& P){
 if(!m){P.push_back(curr);return;}int u=__builtin_ctz(m),R=m^(1<<u);
 for(int q=R;;q=(q-1)&R){if(__builtin_popcount((unsigned)q)<cap){curr.push_back(q|(1<<u));part(R^q,cap,curr,P);curr.pop_back();}if(!q)break;}
}
View make(vector<pair<int,int>> v){
 View V{v,0,0,0,0,0};
 for(auto [F,G]:v){
  for(int i=0;i<5;i++)if(F>>i&1)for(int j=0;j<7;j++)if(G>>j&1)V.cross|=1ull<<(7*i+j);
  for(int j=0,k=0;j<5;j++)for(int i=0;i<j;i++,k++)if((F>>i&1)&&(F>>j&1))V.f|=1<<k;
  for(int j=0,k=0;j<7;j++)for(int i=0;i<j;i++,k++)if((G>>i&1)&&(G>>j&1))V.g|=1<<k;
 }
 V.fs=__builtin_popcount((unsigned)V.f);V.gs=__builtin_popcount((unsigned)V.g);
 return V;
}
bool dis(const View&a,const View&b){return !(a.cross&b.cross)&&!(a.f&b.f)&&!(a.g&b.g);}
const int P=1009;int inv[P];
int rank4(const View *V[4]){
 int A[20][12]={{}},m=0;
 for(int j=0;j<4;j++)for(auto [f,g]:V[j]->blocks){
  for(int j=0;j<5;j++)if(f>>j&1)A[m][j]=1;
  for(int j=0;j<7;j++)if(g>>j&1)A[m][j+5]=P-1;
  m++;
 }
 int r=0;
 for(int i=0;i<12;i++){
  int k=r;while(k<m&&!A[k][i])k++;if(k==m)continue;
  for(int j=i;j<12;j++)swap(A[k][j],A[r][j]);
  for(int j=r+1;j<m;j++)if(A[j][i]){
   int c=A[j][i]*inv[A[r][i]]%P;
   for(int z=i;z<12;z++)A[j][z]=(A[j][z]+P-c*A[r][z]%P)%P;
  }
  r++;
 }
 return r;
}
// Verify the exceptional systems exactly over Q by integral row operations.
using Z=long long;using W=__int128_t;
W aw(W a){return a<0?-a:a;}
W gcdw(W a,W b){a=aw(a);b=aw(b);while(b){auto c=a%b;a=b;b=c;}return a;}
bool exact_positive(const View*V[4]){
 array<array<Z,12>,20>A={};int m=0;
 for(int j=0;j<4;j++)for(auto [f,g]:V[j]->blocks){
  for(int j=0;j<5;j++)if(f>>j&1)A[m][j]=1;
  for(int j=0;j<7;j++)if(g>>j&1)A[m][j+5]=-1;
  m++;
 }
 const auto orig=A;
 vector<int> piv,fre;int r=0;
 for(int i=0;i<12;i++){
   int k=r;while(k<m&&!A[k][i])k++;
   if(k==m){fre.push_back(i);continue;}
   swap(A[k],A[r]);
   for(int z=0;z<m;z++)if(z!=r&&A[z][i]){
     W a=A[r][i],b=A[z][i],g=0;array<W,12>q;
     for(int j=0;j<12;j++){q[j]=a*A[z][j]-b*A[r][j];g=gcdw(g,q[j]);}
     if(!g)g=1;
     for(int j=0;j<12;j++){W x=q[j]/g;assert(aw(x)<=LLONG_MAX);A[z][j]=x;}
   }
   piv.push_back(i);r++;
 }
 assert(fre.size()==1);
 int i=fre[0];W d=1;
 for(int j=0;j<r;j++){
  W q=aw(A[j][piv[j]]);
  d=(d/gcdw(d,q))*q;assert(d<=LLONG_MAX);
 }
 array<Z,12> z={};z[i]=d;
 for(int j=0;j<r;j++){
   W q=-d*A[j][i];assert(q%A[j][piv[j]]==0);q/=A[j][piv[j]];
   assert(aw(q)<=LLONG_MAX);z[piv[j]]=q;
 }
 for(int j=0;j<m;j++){W sum=0;for(int i=0;i<12;i++)sum+=W(orig[j][i])*z[i];assert(sum==0);}
 return all_of(z.begin(),z.end(),[](Z x){return x>0;})||all_of(z.begin(),z.end(),[](Z x){return x<0;});
}
int main(int argc,char**argv){
 inv[1]=1;for(int i=2;i<P;i++)inv[i]=P-(P/i)*inv[P%i]%P;
 vector<vector<int>> F,G;part(31,2,{},F);part(127,4,{},G);
 int type=argc>1?atoi(argv[1]):0;
 View a=type?make({{1,7},{2,8},{4,16},{8,32},{16,64}}):make({{1,3},{2,12},{4,16},{8,32},{16,64}});
 vector<View>A;
 for(auto f:F)for(auto g:G)if(f.size()==g.size()){
  sort(g.begin(),g.end());do{
   vector<pair<int,int>> Q;for(int i=0;i<f.size();i++)Q.push_back({f[i],g[i]});
   auto b=make(Q);
   if(dis(a,b)){A.push_back(b);}
  }while(next_permutation(g.begin(),g.end()));
 }
 assert(A.size()==(type?5892:9672));
 ofstream out("weighted57-positive-"+to_string(type)+".txt");map<int,long long> H;long long pairc=0,quad=0,pos=0;
 for(int i=0;i<A.size();i++){
  const auto &b=A[i];
  vector<int>L;
  for(int j=i+1;j<A.size();j++)if(dis(b,A[j])&&b.fs+A[j].fs<=3&&a.gs+b.gs+A[j].gs<=10)L.push_back(j);
  pairc+=L.size();
  for(int l=0;l<L.size();l++){
   const auto &c=A[L[l]];
   for(int r=l+1;r<L.size();r++){
    const auto &d=A[L[r]];
    if(b.fs+c.fs+d.fs>3||a.gs+b.gs+c.gs+d.gs>12||!dis(c,d))continue;
    const View* V[4]={&a,&b,&c,&d};
    quad++;
    int rk=rank4(V);H[rk]++;
    if(rk<12 && exact_positive(V)){pos++;for(auto p:V){out<<p->blocks.size();for(auto [f,g]:p->blocks)out<<" "<<f<<" "<<g;out<<" ";}out<<"\n";}
   }
  }
 }
 assert(H.size()==2);
 if(!type)assert(pairc==1445544&&quad==4055640&&H[11]==34704&&H[12]==4020936&&pos==288);
 else assert(pairc==635076&&quad==1512744&&H[11]==12864&&H[12]==1499880&&pos==0);
 cout<<"Exact weighted 5:7 first type "<<type<<": admissible later views "<<A.size()<<"; viable pairs "<<pairc<<"; quadruples "<<quad<<"; full-rank "<<H[12]<<"; exact nullity-one "<<H[11]<<"; strictly positive "<<pos<<endl;
}
