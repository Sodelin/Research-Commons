#include <bits/stdc++.h>
using namespace std;
constexpr int N=7,D=12,P=1009;
using Z=long long; using W=__int128_t; using Pt=pair<Z,Z>; using Perm=array<int,N>; using Row=array<Z,D>; using Mat=array<Row,D>;
W aw(W a){return a<0?-a:a;}
W gcdw(W a,W b){a=aw(a);b=aw(b);while(b){auto r=a%b;a=b;b=r;}return a;}
int iv[P];
bool fullmod(const Mat& M){int A[D][D];for(int i=0;i<D;i++)for(int j=0;j<D;j++)A[i][j]=int(M[i][j]+P)%P;
 for(int i=0;i<D;i++){
  int k=i;while(k<D&&!A[k][i])k++;
  if(k==D)return false;
  if(k!=i)for(int j=i;j<D;j++)swap(A[k][j],A[i][j]);
  for(int j=i+1;j<D;j++)if(A[j][i]){
   int q=A[j][i]*iv[A[i][i]]%P;
   for(int z=i;z<D;z++)A[j][z]=(A[j][z]+P-q*A[i][z]%P)%P;
  }
 }
 return true;
}
Mat mat(const Perm& p1,const Perm& p2,const Perm& p3,int t){
 int inv[N];for(int i=0;i<N;i++)inv[p1[i]]=i;
 Mat M={};
 for(int j=0;j<2;j++)for(int i=1;i<N;i++){
  int g=j==0?p2[i]:p3[i],h=inv[g],r=(N-1)*j+i-1,c=j==0?1:t;
  M[r][i-1]++;if(g>0)M[r][g-1]--;
  M[r][i+N-2]+=c;if(h>0)M[r][h+N-2]-=c;
 }
 return M;
}
vector<Row> kernel(Mat A){vector<int>piv,fre;int r=0;
 for(int i=0;i<D;i++){int k=r;while(k<D&&!A[k][i])k++;if(k==D){fre.push_back(i);continue;}
  swap(A[k],A[r]);
  for(int z=0;z<D;z++)if(z!=r&&A[z][i]){
   W m=A[r][i],n=A[z][i],g=0;array<W,D> q;
   for(int j=0;j<D;j++){q[j]=m*A[z][j]-n*A[r][j];g=gcdw(g,q[j]);}
   if(!g)g=1;
   for(int j=0;j<D;j++){auto x=q[j]/g;assert(aw(x)<=LLONG_MAX);A[z][j]=(Z)x;}
  }
  piv.push_back(i);r++;
 }
 vector<Row>K;
 for(int i:fre){W m=1;for(int j=0;j<r;j++){W x=aw(A[j][piv[j]]);m=m/gcdw(m,x)*x;assert(m<=LLONG_MAX);}
  Row q={};q[i]=m;
  for(int j=0;j<r;j++){W num=-m*A[j][i], den=A[j][piv[j]]; assert(den && num%den==0); W x=num/den;assert(aw(x)<=LLONG_MAX);q[piv[j]]=x;}
  K.push_back(q);}
 return K;
}
W cr(Pt a,Pt b,Pt c){return (W(b.first)-a.first)*(W(c.second)-a.second)-(W(b.second)-a.second)*(W(c.first)-a.first);}
vector<Pt> hull(vector<Pt> U){sort(U.begin(),U.end());vector<Pt> H;for(int k=0;k<2;k++){int s=H.size();for(auto p:U){while((int)H.size()>s+1&&cr(H[H.size()-2],H.back(),p)<=0)H.pop_back();H.push_back(p);}H.pop_back();reverse(U.begin(),U.end());}return H;}
bool sep(vector<Pt> F,vector<Pt> G){
 auto V=F;V.insert(V.end(),G.begin(),G.end());
 sort(V.begin(),V.end());if(adjacent_find(V.begin(),V.end())!=V.end())return false;
 auto H=hull(F);if(H.size()<3)return false;
 for(auto p:G){bool good=false;for(int i=0;i<H.size();i++)if(cr(H[i],H[(i+1)%H.size()],p)<0){good=true;break;}if(!good)return false;}
 return true;
}
bool apart(Perm a,Perm b){for(int i=0;i<N;i++)if(a[i]==b[i])return false;return true;}
void show(Perm p){for(int i:p)cout<<i;}
pair<vector<Pt>,vector<Pt>> pts(Row a,Perm p1){
 for(auto x:a) assert(aw(W(x)) <= (W(1)<<60)); // cross products fit signed 128 bits
 vector<Pt> F={{0,0}},G;for(int i=1;i<N;i++)F.push_back({a[i-1],a[i+N-2]});
 int inv[N];for(int i=0;i<N;i++)inv[p1[i]]=i;
 for(int i=0;i<N;i++)G.push_back({F[i].first,F[inv[i]].second});
 return {F,G};
}
bool forcedCollision(const vector<Row>& K,Perm p1){
 vector<vector<Pt>> Pts(2*N);
 for(auto a:K){auto [F,G]=pts(a,p1);for(int i=0;i<N;i++){Pts[i].push_back(F[i]);Pts[i+N].push_back(G[i]);}}
 sort(Pts.begin(),Pts.end());return adjacent_find(Pts.begin(),Pts.end())!=Pts.end();
}
int main(int argc,char **argv){
 const int t=5;
 iv[1]=1;for(int i=2;i<P;i++)iv[i]=P-(P/i)*iv[P%i]%P;
 Perm I={0,1,2,3,4,5,6},Q=I;vector<Perm>A;
 do{if(apart(I,Q))A.push_back(Q);}while(next_permutation(Q.begin(),Q.end()));
 vector<Perm>B={{1,2,3,4,5,6,0},{1,2,3,4,0,6,5},{1,2,3,0,5,6,4},{1,2,0,4,3,6,5}};
 long long cnt=0;map<pair<int,string>,int> stat;
 ofstream unresolved("t5-unresolved-brackets.txt");
 for(Perm p1:B){
   for(Perm p2:A)if(apart(p1,p2))for(Perm p3:A)if(apart(p1,p3)&&apart(p2,p3)){
    cnt++;
    Mat M=mat(p1,p2,p3,t);
    if(fullmod(M)){stat[{0,"full"}]++;continue;}
    auto K=kernel(M);int d=K.size();if(!d){stat[{0,"full"}]++;continue;}
    if(forcedCollision(K,p1)){stat[{d,"collision"}]++;continue;}
    for(const auto& z:K)for(const auto& row:M){
      W sum=0;for(int j=0;j<D;j++)sum+=W(row[j])*z[j];
      assert(sum==0);
    }
    if(d==1){
      auto [F,G]=pts(K[0],p1);
      assert(hull(F).size()>=3 && hull(G).size()>=3);
      assert(!sep(F,G));
    }
    if(d>=2){unresolved<<d;for(auto p:{p1,p2,p3})for(int n:p)unresolved<<" "<<n;
      for(auto a:K)for(auto x:a)unresolved<<" "<<x;unresolved<<"\n";}
    stat[{d,d==1?"hull":"unsampled"}]++;
   }
 }
 assert(cnt==335024);
 map<pair<int,string>,int> want={{{0,"full"},160836},{{1,"collision"},81952},{{1,"hull"},85580},{{2,"collision"},2324},{{2,"unsampled"},4188},{{3,"unsampled"},144}};
 assert(stat==want);
 for(auto &[p,c]:stat)cout<<p.first<<" "<<p.second<<" "<<c<<"\n";cout<<"total "<<cnt<<endl;
}
