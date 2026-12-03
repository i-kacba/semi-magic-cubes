// Compute local packet supports on the rational cell curve. O has index zero.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Tri=array<int,3>;
struct EC {
 int p,k;
 vector<int> inv, X{-1},Y{-1};
 vector<array<int,2>> pt;
 int id(int x,int y)const {int z=pt[x][y>p/2];if(z<0||Y[z]!=y)abort();return z;}
 int mod(long long x) const {int r=x%p;return r<0?r+p:r;}
 int cube(int x) const {return mod((long long)x*x*x);}
 EC(int p,int d):p(p),k(mod(16*d)),inv(p),pt(p,{-1,-1}){
  inv[1]=1;for(int a=2;a<p;a++)inv[a]=p-(long long)(p/a)*inv[p%a]%p;
  vector<vector<int>> ys(p);for(int y=0;y<p;y++)ys[y*y%p].push_back(y);
  for(int x=0;x<p;x++)for(int y:ys[(cube(x)+k)%p]){pt[x][y>p/2]=X.size();X.push_back(x);Y.push_back(y);}
 }
 int add(int a,int b) const {
  if(!a||!b)return a+b;
  int x=X[a],y=Y[a],t=X[b],u=Y[b];
  if(x==t && mod(y+u)==0)return 0;
  int s=x==t?mod(3LL*x*x*inv[mod(2*y)]):mod((long long)(u-y)*inv[mod(t-x)]);
  int r=mod((long long)s*s-x-t);return id(r,mod((long long)s*(x-r)-y));
 }
 int mul(int a,int n)const{int b=0;for(;n;n/=2,a=add(a,a))if(n%2)b=add(a,b);return b;}
 int reduce(int xn,int xd,int yn,int yd)const{
  if(xd%p==0)return 0;
  int a=id(mod((long long)xn*inv[xd%p]),mod((long long)yn*inv[yd%p]));if(a<0)abort();return a;
 }
 vector<int> group(int a,int b)const{
  vector<int> h;set<int>s;
  for(int u=0;;){if(s.count(u))break;
   int t=u;do{s.insert(t);h.push_back(t);t=add(t,a);}while(t!=u);
   u=add(u,b);
  }return h;
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;
 int d=atoi(argv[1]),M=atoi(argv[2]),p;
 while(cin>>p){
  bool prime=true;for(int q=2;q*q<=p;q++)if(p%q==0)prime=false;
  if(!prime || p<5 || d%p==0)abort();
  EC E(p,d);int n=int(E.X.size()),co=n;
  for(int q:{2,3,5,7,11,13})while(co%q==0)co/=q;
  if(co!=1)abort();
  int A,B;if(d==68){A=E.reduce(-8,1,24,1);B=E.reduce(16,1,72,1);}
  else if(d==181){A=E.reduce(12,1,68,1);B=E.reduce(220,9,3572,27);}
  else {A=E.reduce(249,4,3955,8);B=E.reduce(2041,225,211589,3375);}
  auto H=E.group(A,B),J=E.group(E.mul(A,M),E.mul(B,M));
  vector<int> label(n,-1);int count=0;
  for(int t:H)if(label[t]==-1){for(int u:J)label[E.add(t,u)]=count;count++;}
  if(count==1)abort();
  int nr=0;for(int r=0;r<p;r++){int f=d==68?E.cube(r)-6*r-10:d==181?E.cube(r)-r*r+2*r-5:E.cube(r)-r*r+13*r+3;if(E.mod(f)==0)nr++;}
  // Exclude primes ramified in the field/polynomial chart from the inert refinement.
  set<Tri>S;auto put=[&](int a,int b,int c){
   if(min({a,b,c})<0)abort();
   Tri t={label[a],label[b],label[c]};if(*min_element(t.begin(),t.end())<0)return;
   sort(t.begin(),t.end());S.insert(t);
  };
  if(nr!=0)put(0,0,0);
  for(int z=1;z<p;z++)if(E.cube(z)==1)for(int t:H)if(t)put(0,t,E.id(E.mod(z*E.X[t]),E.mod(-E.Y[t])));
  vector<int> cubes(p);vector<vector<int>> roots(p),sqrt(p);
  for(int a=0;a<p;a++){cubes[a]=E.cube(a);roots[cubes[a]].push_back(a);sqrt[a*a%p].push_back(a);}
  for(int a=0;a<p;a++)for(int b=a;b<p;b++){
   int u=cubes[a],v=cubes[b];
   for(int s:sqrt[E.mod(d+4LL*u*v)])for(int c:roots[(u+v+s)%p])if(c>=b){
    int w=cubes[c];
    put(E.id(E.mod(4LL*b*c),E.mod(4*(u-v-w))),E.id(E.mod(4LL*a*c),E.mod(4*(v-u-w))),E.id(E.mod(4LL*a*b),E.mod(4*(w-u-v))));
   }
  }

  cout<<p<<" "<<count<<" "<<H.size()<<" "<<J.size()<<" "<<S.size()<<"\n";
  for(int i=0;i<M;i++)for(int j=0;j<M;j++)cout<<label[E.add(E.mul(A,i),E.mul(B,j))]<<" ";
  cout<<"\n";for(auto t:S)cout<<(1LL*t[0]*count+t[1])*count+t[2]<<" ";cout<<"\n";
 }
}
