/* Sieve the third coordinate without bounding its archimedean height. */
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using I=std::int64_t;
using V=std::array<I,3>;
using C=std::array<V,10>;
using Word=std::uint64_t;
struct Term { V value; std::array<short,3> coord; };
V cubic(int a,int b,int c,const C& f){
 I z[]={a,b,c};V r{};int m=0;
 for(int i=0;i<3;i++)for(int j=i;j<3;j++)for(int k=j;k<3;k++,m++)for(int l=0;l<3;l++)r[l]+=z[i]*z[j]*z[k]*f[m][l];return r;
}
int mod(I n,int p){int r=n%p;return r<0?r+p:r;}
int bucket(V v){return (mod(v[0],63)*63+mod(v[1],63))*63+mod(v[2],63);}
struct Place {
 int p,a,b,c,k;
 std::vector<char> cubes;
 int at(V v)const{return mod(a*v[0]+b*v[1]+c*v[2],p);}
};
int main(int argc,char** argv){
 if(argc!=4)return 1;
 int H=std::atoi(argv[1]),part=std::atoi(argv[2]),parts=std::atoi(argv[3]),d,dir;
 std::array<C,3> f;std::cin>>d>>dir;for(auto& g:f)for(auto& v:g)for(auto& i:v)std::cin>>i;
 std::ifstream in("places.txt");std::vector<Place> places;Place q;
 while(in>>q.p>>q.a>>q.b>>q.c>>q.k){
  q.k=0;for(int k:{0,6,9}){q.k=q.at(f[1][k]);if(q.k)break;}if(!q.k)return 2;
  q.cubes.assign(q.p,0);for(I i=0;i<q.p;i++)q.cubes[mod(q.k*i*i*i,q.p)]=1;places.push_back(q);
 }
 std::unordered_set<int> yb;for(int a=0;a<63;a++)for(int b=0;b<63;b++)for(int c=0;c<63;c++)yb.insert(bucket(cubic(a,b,c,f[1])));
 std::unordered_map<int,std::vector<Term>> X,Z;
 for(int a=-H;a<=H;a++)for(int b=-H;b<=H;b++)for(int c=-H;c<=H;c++){
  if(!a&&!b&&!c)continue;
  std::array<short,3> co{short(a),short(b),short(c)};V z=cubic(a,b,c,f[2]);int id=bucket(z);
  if(id%parts==part)Z[id].push_back({z,co});
  if(a<0||(a==0&&b<0)||(a==0&&b==0&&c<0))continue;
  V x=cubic(a,b,c,f[0]);X[bucket(x)].push_back({x,co});
 }
 unsigned long long tested=0,out=0;
 for(const auto& [rz,zs]:Z){
  const int nf=10,words=(zs.size()+63)/64;
  std::array<std::vector<Word>,nf> masks;
  for(int j=0;j<nf;j++){
   auto& g=places[j];auto& mask=masks[j];mask.resize(words*g.p);
   std::vector<int> zv;for(auto& z:zs)zv.push_back(g.at(z.value));
   for(int a=0;a<g.p;a++)for(unsigned i=0;i<zs.size();i++)if(g.cubes[(a+zv[i])%g.p])mask[a*words+i/64]|=Word(1)<<(i%64);
  }
  for(const auto& [rx,xs]:X){
   int ry=((rx%63+rz%63)%63)+63*((rx/63%63+rz/63%63)%63)+3969*((rx/3969+rz/3969)%63);
   if(!yb.count(ry))continue;
   tested+=std::uint64_t(xs.size())*zs.size();
   for(const auto& x:xs){
    std::array<const Word*,nf> mask;for(int j=0;j<nf;j++)mask[j]=masks[j].data()+words*places[j].at(x.value);
    for(int w=0;w<words;w++){
     Word ok=mask[0][w]&mask[1][w]&mask[2][w]&mask[3][w]&mask[4][w];
     if(!ok)continue;
     ok&=mask[5][w]&mask[6][w]&mask[7][w]&mask[8][w]&mask[9][w];
     while(ok){
      int bit=__builtin_ctzll(ok);ok&=ok-1;
      const auto& z=zs[w*64+bit];V sum;for(int i=0;i<3;i++)sum[i]=x.value[i]+z.value[i];
      bool pass=true;for(unsigned i=nf;i<places.size();i++)if(!places[i].cubes[places[i].at(sum)]){pass=false;break;}
      if(pass){for(auto v:{x.coord,z.coord})for(auto n:v)std::cout<<n<<" ";std::cout<<std::endl;++out;}
     }
    }
   }
  }
 }
 std::cerr<<H<<" "<<part<<" "<<parts<<" "<<tested<<" "<<out<<std::endl;
}
