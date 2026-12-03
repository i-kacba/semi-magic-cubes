// Degree-independent branch-valuation compatibility for an ordered 3x3 grid.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
using namespace std;
constexpr int count9=19683;
using Nine=array<int,9>;
vector<Nine> sym;
int powers[9];
Nine decode(int n){Nine a{};for(int& x:a){x=n%3;n/=3;}return a;}
int encode(const Nine& a){int n=0;for(int i=0;i<9;i++)n+=powers[i]*a[i];return n;}
int best[count9];
vector<int> stab[count9];
int images[count9][72];
int admissible[count9];
// Give matching residues the earliest possible valuation on each surviving edge.
bool local(const Nine& a){
 int mask=511,miss=0;
 for(int k=0;miss<3;k++){
  int parent[6]={0,1,2,3,4,5};
  auto root=[&](int i){while(i!=parent[i])i=parent[i];return i;};
  for(int j=0;j<9;j++)if((mask>>j&1)&&a[j]!=k%3)parent[root(j/3)]=root(3+j%3);
  int left=mask;
  for(int j=0;j<9;j++)if((mask>>j&1)&&root(j/3)!=root(3+j%3))left^=1<<j;
  if(k==0 && left==mask)return false;
  if(!left)return true;
  miss=left==mask?miss+1:0;mask=left;
 }
 return false;
}
int main(int argc,char** argv){
 bool output=argc>1;
 for(int i=0,k=1;i<9;i++,k*=3)powers[i]=k;
 array<int,3> r={0,1,2},c=r;
 do{do{for(int t=0;t<2;t++){Nine a{};for(int i=0;i<9;i++)a[i]=t?3*c[i%3]+r[i/3]:3*r[i/3]+c[i%3];sym.push_back(a);}}
 while(next_permutation(c.begin(),c.end()));}while(next_permutation(r.begin(),r.end()));
 vector<int> allowed;
 for(int i=0;i<count9;i++){
  Nine v=decode(i);admissible[i]=local(v)&&i!=0;
  if(admissible[i])allowed.push_back(i);
  best[i]=count9;
  for(int s=0;s<72;s++){
   Nine w{};for(int j=0;j<9;j++)w[j]=v[sym[s][j]];
   int k=encode(w);images[i][s]=k;best[i]=min(k,best[i]);
   if(i==k)stab[i].push_back(s);
  }
 }
 fprintf(stderr,"locally admissible nonconstant branch tables %zu\n",allowed.size());
 for(int kind=0;kind<3;kind++)for(int D=0;D<3;D++){
  int total[3]={};int unordered[3]={};
  for(int a:allowed)if(best[a]==a)for(int b:allowed){
   if(kind==2&&a!=b)continue;
   if(any_of(stab[a].begin(),stab[a].end(),[&](int j){return images[b][j]<b;}))continue;
   auto x=decode(a),y=decode(b);Nine z{};
   for(int i=0;i<9;i++)z[i]=(D-x[i]-y[i]+6)%3;
   int c=encode(z);if(!admissible[c] || (kind>=1 && b!=c))continue;
   // Nonconstant exponent column residues make all three points branch.
   bool rank2=false;int u=0,v=0;
   for(int i=1;i<9;i++){
    int f=(x[i]-x[0]+3)%3,g=(y[i]-y[0]+3)%3;
    if((u||v)&&(u*g-v*f)%3)rank2=true;
    if(f||g){u=f;v=g;}
   }
   int m=rank2?2:1;
   total[m]++;
   // For split orbits also forget the labels of the three branch points.
   array<int,3> w={a,b,c};
   bool chosen=true;
   if(kind==0)for(int s=0;s<72;s++){
    array<int,3> v={images[a][s],images[b][s],images[c][s]};
    sort(v.begin(),v.end());if(v<w){chosen=false;break;}
   }
   if(chosen)unordered[m]++;
   if(output)printf("%d %d %d %d %d %d %d\n",kind,D,m,a,b,c,int(chosen));
  }
  printf("type %d degree mod 3 %d ordered rank1 %d rank2 %d unordered %d %d\n",kind,D,total[1],total[2],unordered[1],unordered[2]);
 }
}
