#include <bits/stdc++.h>
using namespace std;
long long det(vector<vector<long long>> A){
 long long z=1,s=1;
 for(int i=0;i<(int)A.size()-1;i++){
  int k=i;while(k<A.size()&&!A[k][i])k++;if(k==A.size())return 0;
  if(k!=i){swap(A[k],A[i]);s=-s;}
  long long q=A[i][i];
  for(int j=i+1;j<A.size();j++)for(int k=i+1;k<A.size();k++){long long v=q*A[j][k]-A[j][i]*A[i][k];assert(v%z==0);A[j][k]=v/z;}
  z=q;
 }
 return s*A.back().back();
}
int main(){
 constexpr int n=7; vector<pair<int,int>> P;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)P.push_back({i,j});
 long long count=0,bad=0;map<vector<int>,int> H; vector<pair<int,int>> example;
 for(int M=0;M<(1<<21);M++){
  if(__builtin_popcount(M)!=8)continue;array<int,n> A={};
  for(int j=0;j<21;j++)if(M>>j&1){auto [u,v]=P[j];A[u]|=1<<v;A[v]|=1<<u;}
  int U=1,V=1;while(V){int i=__builtin_ctz(V);V^=1<<i;V|=A[i]&~U;U|=A[i];}
  if(U!=127)continue;
  count++;
  vector<vector<long long>> B(n,vector<long long>(n));
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)B[i][j]=i==j?3:-((A[i]>>j)&1);
  bool good=true;
  for(int i=n;i>0;i--){
   if(det(B)<=0){good=false;break;}
   B.pop_back();for(auto& r:B)r.pop_back();
  }
  if(!good){
   bad++;vector<int>d;for(int a:A)d.push_back(__builtin_popcount(a));sort(d.begin(),d.end());H[d]++;
   if(example.empty())for(int j=0;j<21;j++)if(M>>j&1)example.push_back(P[j]);
  }
 }
 assert(count==156555 && bad==0);
 cout<<"connected 7-vertex graphs with 8 edges "<<count<<"; 3I-A not PD: "<<bad<<endl;
 for(auto [d,k]:H){for(int x:d)cout<<x;cout<<":"<<k<<" ";}cout<<endl;
 for(auto [a,b]:example)cout<<a<<","<<b<<" ";cout<<endl;
}
