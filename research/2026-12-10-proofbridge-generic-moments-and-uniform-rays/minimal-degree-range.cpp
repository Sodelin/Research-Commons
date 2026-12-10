#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I=int64_t;
const I P=1000003;
I mod(I x){I r=x%P;return r>=0?r:r+P;}
I powm(I x,int d){I r=1;x=mod(x);while(d-- > 0)r=r*x%P;return r;}
I inv[P];I C[80][80];
using Point=array<I,2>;
I dot(Point a,Point b){return a[0]*b[0]+a[1]*b[1];}
I orient(Point a,Point b,Point c){return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);}
vector<I> row(const vector<Point>& p,Point normal,int d){
 int n=p.size();vector<I> out(2*n);
 for(int i=0;i<n;i++){
  int j=(i+1)%n;Point e={p[j][0]-p[i][0],p[j][1]-p[i][1]};
  I z=dot(normal,p[i]),q=dot(normal,e),w0=0,w1=0;
  for(int k=0;k<=d;k++){
   I a=C[d][k]*powm(z,d-k)%P*powm(q,k)%P;
   w1=(w1+a*inv[k+2])%P;
   w0=(w0+a*inv[k+2]%P*inv[k+1])%P;
  }
  out[2*i]=mod(out[2*i]+w0*e[1]);out[2*i+1]=mod(out[2*i+1]-w0*e[0]);
  out[2*j]=mod(out[2*j]+w1*e[1]);out[2*j+1]=mod(out[2*j+1]-w1*e[0]);
 }
 return out;
}
array<I,2> rankq(vector<vector<I>> A) {
 int m=A.size(),n=A[0].size(),r=0;I det=1;
 for(int j=0;j<n&&r<m;j++){
  int k=r;while(k<m&&A[k][j]==0)k++;
  if(k==m) continue;
  if(k!=r){swap(A[r],A[k]);det=-det;}
  I v=A[r][j],w=inv[v];det=mod(det*v);
  for(int i=r+1;i<m;i++)if(A[i][j]){
   I z=A[i][j]*w%P;A[i][j]=0;
   for(int k=j+1;k<n;k++)A[i][k]=mod(A[i][k]-z*A[r][k]);
  }
  r++;
 }
 return {r,mod(det)};
}
int main(){
 for(I d=2;d*d<=P;d++)if(P%d==0)return 1;
 inv[1]=1;for(I i=2;i<P;i++)inv[i]=mod(-(P/i)*inv[P%i]);
 for(int d=0;d<80;d++){C[d][0]=C[d][d]=1;for(int i=1;i<d;i++)C[d][i]=(C[d-1][i-1]+C[d-1][i])%P;}
 const Point normals[4]={{0,1},{-1,0},{-1,2},{-2,-1}};
 int total=0;
 for(int n=5;n<=64;n++){
  int d=(n+2)/2,variant=0;array<I,2> q={0,0};
  for (variant=0;variant<5;variant++){
   vector<Point> v;
   for(I i=0;i<n;i++)
    v.push_back({i, (variant?7*i*i+(i*i*i+(2*variant+1)*i+1)%(4+variant):i*i)+((n%2)?i*i*i:0)});
   bool convex=true;
   for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)
    if(orient(v[a],v[b],v[c])<=0)convex=false;
   if(!convex)continue;
   vector<vector<I>> A;
   for(int i=0;i<=d;i++)for(int j=0;j<=i&&j<4;j++)A.push_back(row(v,normals[j],i));
   q=rankq(A);
   if(q[0]==2*n)break;
  }
  if(q[0]!=2*n){cout<<"failed N="<<n<<" rank "<<q[0]<<"\n";return 3;}
  if(n<=8||n>=62||variant)cout<<"N "<<n<<" degree "<<d<<" rank "<<q[0]<<" pivot-product "<<q[1]<<" variant "<<variant<<"\n";
  total++;
 }
 cout<<total<<" modular exact full-rank witnesses (N=5..64), no failures, prime "<<P<<"\n";
}
