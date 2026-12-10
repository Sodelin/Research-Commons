#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using M=uint16_t;
struct E {int a,b;};
vector<E> edges;
vector<M> matchings;
vector<array<int,10>> rows[4];
const int P=10007;
int mod(int x){int r=x%P;return r>=0?r:r+P;}
int inv[P];
int ccount(M x){return __builtin_popcount((unsigned)x);}
bool edge(M m,int i){return m&(M(1)<<i);}
M mask(int a,int b){if(a>b)swap(a,b);for(int i=0;i<15;i++)if(edges[i].a==a&&edges[i].b==b)return M(1)<<i;return 0;}
bool valid(M m) {
 int used=0,adj=0;
 for(int i=0;i<15;i++)if(edge(m,i)){
  auto [a,b]=edges[i];
  if(used&((1<<a)|(1<<b)))return false; used|=(1<<a)|(1<<b);
  if(b-a==1||b-a==5)adj++;
  for(int j=0;j<i;j++)if(edge(m,j)){
   auto [c,d]=edges[j];if((a<c&&c<b&&b<d)||(c<a&&a<d&&d<b))return false;
  }
 }
 return adj<=2;
}
int rankq(array<M,4> mm){
 int A[12][10]={};int m=0;
 for(int i=0;i<4;i++)for(int e=0;e<15;e++)if(edge(mm[i],e)){
  for(int j=0;j<10;j++)A[m][j]=rows[i][e][j];
  m++;
 }
 int r=0;
 for(int j=0;j<10&&r<m;j++){
  int k=r;while(k<m&&A[k][j]==0)k++;
  if(k==m) continue;
  for(int q=j;q<10;q++)swap(A[r][q],A[k][q]);
  int qinv=inv[A[r][j]];
  for(int i=r+1;i<m;i++)if(A[i][j]){
   int z=A[i][j]*qinv%P;
   for(int k=j+1;k<10;k++)A[i][k]=mod(A[i][k]-z*A[r][k]);
   A[i][j]=0;
  }
  r++;
 }
 return r;
}
long long hist[4][11]={}, patterns[4]={};
ofstream out;
void visit(int dx,int first,M occupied,array<M,4> c){
 if(dx==4){
  int deg[6]={};
  for(int e=0;e<15;e++)if(edge(occupied,e)){auto [a,b]=edges[e];deg[a]++;deg[b]++;}
  for(int z:deg)if(z<3)return;
  patterns[first]++;
  int rr=rankq(c);hist[first][rr]++;
  if(rr<10)out<<first<<" "<<int(c[0])<<" "<<int(c[1])<<" "<<int(c[2])<<" "<<int(c[3])<<" "<<rr<<"\n";
  return;
 }
 M canonical=mask(0,1)|mask(2,5)|mask(3,4);
 for(M a:matchings){
  if(a&occupied)continue;
  if(dx==first&&a!=canonical)continue;
  if(dx<first&&ccount(a)==3)continue;
  if(ccount(a|occupied)+3*(3-dx)<9)continue;
  c[dx]=a;visit(dx+1,first,a|occupied,c);
 }
}
int main(int argc,char**argv){
 const array<E,4> dir={E{1,0},E{0,1},E{2,1},E{-1,2}};
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)edges.push_back({a,b});
 for(int i=1;i<P;i++){if(i==1)inv[i]=1;else inv[i]=mod(-(P/i)*inv[P%i]);}
 for(int d=0;d<4;d++)for(auto [a,b]:edges){
  array<int,10> v{};auto [u,w]=dir[d];if(a){v[2*(a-1)]=mod(-w);v[2*(a-1)+1]=mod(u);}
  v[2*(b-1)]=mod(w);v[2*(b-1)+1]=mod(-u);rows[d].push_back(v);
 }
 int stats[4]={};for(int m=0;m<(1<<15);m++)if(valid(m)){matchings.push_back(m);stats[ccount(m)]++;}
 out.open(argc>1?argv[1]:"hex-rank-survivors.txt");
 cout<<"match counts:"; for(int z:stats)cout<<" "<<z;cout<<"\n";
 for(int first=0;first<4;first++)visit(0,first,0,{});
 for(int i=0;i<4;i++){cout<<"first perfect "<<i<<": "<<patterns[i]<<"; modular ranks";for(int rr=0;rr<=10;rr++)if(hist[i][rr])cout<<" "<<rr<<":"<<hist[i][rr];cout<<"\n";}
}
