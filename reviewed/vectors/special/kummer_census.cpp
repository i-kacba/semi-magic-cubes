// Binary value forms with prescribed branch support, in ascending powers of x.
// Build with -O3 -std=c++17 -DPRIME=5 (or 7, 11).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int p=PRIME, maxd=26, bits=p<8?4:5, lanes=64/bits;
constexpr uint64_t guard=[](){uint64_t t=0;for(int i=0;i<lanes;i++)t=(t<<bits)+(1<<(bits-1));return t;}();
using Poly=vector<int>;
using Nine=array<int,9>;
int degree,kind,inv[p];
int mod(int x){x%=p;return x<0?x+p:x;}
struct Word { uint64_t a=0,b=0,c=0;
 bool operator<(const Word& s)const {return a!=s.a?a<s.a:b!=s.b?b<s.b:c<s.c;}
 bool operator==(const Word& s)const{return a==s.a&&b==s.b&&c==s.c;}
 int at(int i)const{return ((i<lanes?a:i<2*lanes?b:c)>>(bits*(i%lanes)))&((1<<bits)-1);}
 void set(int i,int x){(i<lanes?a:i<2*lanes?b:c)|=uint64_t(x)<<(bits*(i%lanes));}
};
uint64_t minusword(uint64_t a,uint64_t b){
 uint64_t t=guard+a-b,borrow=(~t&guard)>>(bits-1);
 return (t&~guard)-borrow*((1<<(bits-1))-p);
}
Word diff(Word a,Word b){return {minusword(a.a,b.a),minusword(a.b,b.b),minusword(a.c,b.c)};}
Word times(Word a,int k){Word w;for(int i=0;i<=degree;i++)w.set(i,a.at(i)*k%p);return w;}
uint64_t hash64(uint64_t x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;return x*0x94d049bb133111ebull;}
struct Hash { size_t operator()(const Word& x)const{return hash64(x.a+hash64(x.b+hash64(x.c)));} };
using Pair=array<int,2>;
Poly mul(const Poly& a,const Poly& b){Poly v(a.size()+b.size()-1);
 for(size_t i=0;i<a.size();i++)for(size_t j=0;j<b.size();j++)v[i+j]+=a[i]*b[j];
 for(int& x:v)x%=p;return v;}
void trim(Poly& a){while(!a.empty()&&!a.back())a.pop_back();}
Poly gcd(Poly a,Poly b){trim(a);trim(b);while(!b.empty()){
 while(a.size()>=b.size()){int k=a.size()-b.size(),v=a.back()*inv[b.back()]%p;
 for(size_t j=0;j<b.size();j++)a[j+k]=mod(a[j+k]-v*b[j]);trim(a);}
 swap(a,b);}return a;}
struct Line{Poly form;array<int,3> exponent;};
vector<Line> lines;
vector<Word> section;
unordered_map<Word,int,Hash> lookup;
int line(int id){return (id-1)/(p-1);}
int scaled(int id,int k){return line(id)*(p-1)+(1+(id-1)%(p-1))*k%p;}
void make_lines(){
 vector<Poly> branch;
 if(kind==0)branch={{0,1},{1,0},{p-1,1}};
 if(kind==1){int n=2;while(inv[n] && [&]{for(int j=1;j<p;j++)if(j*j%p==n)return true;return false;}())++n;
 branch={{1,0},{p-n,0,1}};}
 if(kind==2){int c=1;while([&]{for(int j=0;j<p;j++)if((j*j*j+j+c)%p==0)return true;return false;}())++c;
 branch={{c,1,0,1}};}
 int total=1;for(auto& b:branch)total*=3;
 for(int mask=0;mask<total;mask++){
  int z=mask;Poly w={1};array<int,3> e{};int pos=0;
  for(auto& f:branch){int u=z%3;z/=3;
   for(size_t i=1;i<f.size();i++)e[pos++]=u;
   for(int j=0;j<u;j++)w=mul(w,f);
  }
  int rem=degree+1-w.size();if(rem<0 || rem%3)continue;
  int m=rem/3;
  for(int j=0,n=1;j<=m;j++,n*=p)for(int tail=0;tail<n;tail++){
   Poly h(m+1);h[j]=1;int v=tail;
   for(int i=0;i<j;i++){h[i]=v%p;v/=p;}
   Poly f=mul(w,mul(h,mul(h,h)));
   lines.push_back({f,e});
  }
 }
 section.push_back({});
 for(auto& l:lines){
  for(int k=1;k<p;k++){Word w;for(int i=0;i<=degree;i++)w.set(i,l.form[i]*k%p);
    int id=section.size();assert(lookup.emplace(w,id).second);section.push_back(w);}
 }
}
bool disjoint(Pair a,Pair b){return line(a[0])!=line(b[0])&&line(a[1])!=line(b[0])&&line(a[0])!=line(b[1])&&line(a[1])!=line(b[1]);}
unordered_map<Word,vector<Pair>,Hash> rich;
struct Entry {Word w;Pair q;};
uint64_t visits=0,triples=0;
void collect(vector<Entry>& packet){
 sort(packet.begin(),packet.end(),[](const Entry& a,const Entry& b){return a.w<b.w;});
 for(size_t i=0,j;i<packet.size();i=j){
  for(j=i+1;j<packet.size()&&packet[i].w==packet[j].w;j++){}
  if(j<i+3)continue;
  uint64_t found=0;
  for(size_t x=i;x<j;x++)for(size_t y=i;y<x;y++)if(disjoint(packet[x].q,packet[y].q))
   for(size_t z=i;z<y;z++)if(disjoint(packet[z].q,packet[y].q)&&disjoint(packet[z].q,packet[x].q))++found;
  if(!found)continue;
  triples+=found;auto& fam=rich[packet[i].w];
  assert(fam.empty());
  for(size_t x=i;x<j;x++)fam.push_back(packet[x].q);
 }
}
void census(){
 const int step=3;
 // Cells agreeing before this block are in the same list. Within such a
 // list use their short projected coefficients to find every prescribed gap.
 vector<vector<int>> blocks(1);
 for(int i=1;i<(int)section.size();i++)blocks[0].push_back(i);
 for(int lo=0;lo<=degree && !blocks.empty();lo+=step){
  int l=min(step,degree+1-lo),n=1;for(int i=0;i<l;i++)n*=p;
  vector<vector<int>> next;
  vector<vector<int>> groups;
  vector<vector<Pair>> joins(n);
  for(auto& block:blocks){
   vector<vector<int>> by(n);vector<int> keys;
   for(int id:block){
    int key=0;for(int i=lo+l-1;i>=lo;i--)key=p*key+section[id].at(i);
    if(by[key].empty())keys.push_back(key);by[key].push_back(id);
   }
   vector<int> group(n);
   for(int k:keys){group[k]=groups.size();groups.push_back(move(by[k]));}
   for(int a:keys)for(int b:keys)if(a!=b){
    int pivot=0,idx=0,s=1,u=a,v=b;
    for(int i=0;i<l;i++,s*=p){int c=mod(u%p-v%p);u/=p;v/=p;if(!pivot)pivot=c;idx+=c*s;}
    if(pivot==1)joins[idx].push_back({group[a],group[b]});
   }
  }
  for(const auto& join:joins)if(!join.empty()){
   uint64_t count=0;for(auto [a,b]:join)count+=groups[a].size()*groups[b].size();
   auto scan=[&](auto visit){
    for(auto [a,b]:join)for(int x:groups[a])for(int y:groups[b])if(line(x)<line(y))
     visit(diff(section[x],section[y]),x,y);
   };
   vector<Entry> packet;
   if(count<50000)scan([&](Word w,int x,int y){++visits;packet.push_back({w,{x,y}});});
   else{
    size_t mask=1;while(mask<count && mask<(1u<<24))mask*=2;--mask;
    vector<uint8_t> filter(mask+1);Hash hash;
    scan([&](Word w,int,int){++visits;auto& c=filter[hash(w)&mask];if(c<3)++c;});
    size_t slices=1;while(count/slices>50000000)slices*=2;
    for(size_t slice=0;slice<slices;slice++){
     packet.clear();
     scan([&](Word w,int x,int y){size_t h=hash(w);
      if(((h>>32)&(slices-1))==slice && filter[h&mask]>=3)packet.push_back({w,{x,y}});});
     if(slices>1)collect(packet);
    }
    if(slices>1)continue;
   }
   collect(packet);
  }
  for(auto& g:groups)if(g.size()>=2)next.push_back(move(g));
  blocks.swap(next);
 }
}
int pivot(Word w){for(int i=0;i<=degree;i++)if(int k=w.at(i))return k;return 0;}
Pair flip(Pair q){return {scaled(q[1],p-1),scaled(q[0],p-1)};}
using Matrix=array<array<int,3>,3>;
set<Nine> patterns;
uint64_t completions=0,based=0,constant_shape=0,branch_drops=0;
map<int,uint64_t> accepted;
bool proportional(Word a,Word b){int k=pivot(a),l=pivot(b);return !k||!l||times(a,l)==times(b,k);}
int mode(const Nine& grid,Nine& pattern){
 bool seen[3]{};int rank=0;array<int,3> axis{};
 auto origin=lines[line(grid[0])].exponent;
 for(int j=0;j<9;j++){
  auto e=lines[line(grid[j])].exponent;array<int,3> delta{};
  for(int k=0;k<3;k++){
   delta[k]=(e[k]-origin[k]+3)%3;seen[k]|=delta[k]!=0;
  }
  pattern[j]=e[0]+3*e[1]+9*e[2];
  if(delta==array<int,3>{})continue;
  if(!rank){axis=delta;rank=1;}
  else if(delta!=axis && (delta[0]+axis[0])%3+(delta[1]+axis[1])%3+(delta[2]+axis[2])%3)rank=2;
 }
 return seen[0]&&seen[1]&&seen[2]?rank:0;
}
void finish(Nine& g){
 ++completions;
 Poly h;bool inf=false;
 for(int j:g){auto& a=lines[line(j)].form;inf|=a.back()!=0;if(h.size()!=1)h=gcd(h,a);}
 if(!inf || h.size()!=1){++based;return;}
 if(proportional(diff(section[g[0]],section[g[1]]),diff(section[g[0]],section[g[2]]))||
    proportional(diff(section[g[0]],section[g[3]]),diff(section[g[0]],section[g[6]]))){++constant_shape;return;}
 Nine pattern;int m=mode(g,pattern);if(!m){++branch_drops;return;}
 accepted[m]++;patterns.insert(pattern);
 printf("grid %d %d %d %d",p,degree,kind,m);
 for(int id:g){printf(" ");for(int j=0;j<=degree;j++)putchar("0123456789a"[section[id].at(j)]);}
 putchar('\n');
}
void complete(){
 for(auto& [key,v]:rich){
  for(size_t i=0;i<v.size();i++)for(size_t j=0;j<i;j++)if(disjoint(v[i],v[j]))
   for(size_t k=0;k<j;k++)if(disjoint(v[k],v[i])&&disjoint(v[k],v[j])){
    for(int b=0;b<2;b++){
     Pair a=v[i],q=b?flip(v[j]):v[j];
     Word h=diff(section[a[0]],section[q[0]]);int s=pivot(h);assert(s);
     auto list=rich.find(times(h,inv[s]));if(list==rich.end())continue;
     for(auto t:list->second)for(int f=0;f<2;f++){
      auto w=f?flip(t):t;for(int& x:w)x=scaled(x,s);
      if(!disjoint(w,a)||!disjoint(w,q)||!disjoint(w,v[k]))continue;
      for(int c=0;c<2;c++){
       auto z=c?flip(v[k]):v[k];
       Word want=diff(section[z[0]],diff(section[a[0]],section[w[0]]));
       auto it=lookup.find(want);if(it==lookup.end())continue;
       int id=it->second;Pair last={id,id};
       if(!disjoint(last,a)||!disjoint(last,q)||!disjoint(last,z)||!disjoint(last,w))continue;
       Nine g={a[0],q[0],z[0],a[1],q[1],z[1],w[0],w[1],id};
       finish(g);
      }
     }
    }
   }
 }
}
int main(int argc,char** argv){
 assert(argc==3);degree=atoi(argv[1]);kind=atoi(argv[2]);assert(degree>0&&degree<=maxd&&kind>=0&&kind<=2);
 for(int k=1;k<p;k++)for(int j=1;j<p;j++)if(k*j%p==1)inv[k]=j;
 make_lines();census();complete();
 assert(visits==uint64_t(lines.size())*(lines.size()?lines.size()-1:0)*(p-1)/2);
 fprintf(stderr,"%d %d %d forms %zu pairs %lu rich %zu triples %lu grids %lu based %lu constant %lu otherbranch %lu e3 %lu e9 %lu\n",
 p,degree,kind,lines.size(),visits,rich.size(),triples,completions,based,constant_shape,branch_drops,accepted[1],accepted[2]);
}
