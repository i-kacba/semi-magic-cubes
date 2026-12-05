#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>
using I=std::int64_t;
using V=std::array<I,3>;
struct Hash { size_t operator()(const V& v)const{return std::uint64_t(v[0])*0x9e3779b97f4a7c15ULL ^ std::uint64_t(v[1])*0x94d049bb133111ebULL ^ std::uint64_t(v[2])*0xbf58476d1ce4e5b9ULL;} };
using C=std::array<V,10>;
V eval(V z,const C& f){
 V r{};int m=0;
 for(int i=0;i<3;i++)for(int j=i;j<3;j++)for(int k=j;k<3;k++,m++)for(int l=0;l<3;l++)r[l]+=z[i]*z[j]*z[k]*f[m][l];
 return r;
}
int main(int argc,char** argv){
 if(argc!=3)return 1;int H=std::atoi(argv[1]),m=std::atoi(argv[2]),d,id;
 auto residue=[m](V a){for(auto& x:a){x%=m;if(x<0)x+=m;}return a;};
 auto sub=[m](V a,V b){for(int i=0;i<3;i++){a[i]-=b[i];if(a[i]<0)a[i]+=m;}return a;};
 while(std::cin>>d>>id){
  std::array<C,3> f;for(auto& g:f)for(auto& q:g)for(auto& k:q)std::cin>>k;
  using Term=std::pair<V,V>;using B=std::unordered_map<V,std::vector<Term>,Hash>;
  B X,Z;std::unordered_map<V,V,Hash> Y;
  std::unordered_map<V,std::unordered_map<V,V,Hash>,Hash> Yb;
  for(int a=-H;a<=H;a++)for(int b=-H;b<=H;b++)for(int c=-H;c<=H;c++){
   V v={a,b,c};if(v==V{})continue;
   V x=eval(v,f[0]),y=eval(v,f[1]),z=eval(v,f[2]);
   if(v>V{})X[residue(x)].push_back({x,v});
   Z[residue(z)].push_back({z,v});Yb[residue(y)].emplace(y,v);
  }
  std::cerr<<d<<" "<<H<<" "<<X.size()<<" "<<Yb.size()<<" "<<Z.size()<<std::endl;
  auto key=[](V a){return (std::uint64_t(a[0])*375041U+std::uint64_t(a[1])*4123457U+std::uint64_t(a[2])*1088197U)&65535;};
  std::unordered_map<V,std::array<std::uint64_t,1024>,Hash> filters;
  for(auto& row:Yb){auto& filter=filters[row.first];for(auto& y:row.second){auto k=key(y.first);filter[k>>6]|=1ULL<<(k&63);}}
  std::unordered_map<V,std::vector<unsigned>,Hash> zkeys;for(auto& row:Z){auto& v=zkeys[row.first];for(auto& z:row.second)v.push_back(key(z.first));}
  bool found=false;unsigned long long pairs=0;
  for(const auto& [rx,xs]:X){
   for(const auto& [ry,ys]:Yb){
    auto itz=Z.find(sub(ry,rx));if(itz==Z.end())continue;
    pairs+=xs.size()*itz->second.size();
    auto& filter=filters[ry];auto& keys=zkeys[itz->first];
    for(const auto& [x,v]:xs){auto xx=key(x);for(size_t zi=0;zi<keys.size();++zi){
     auto k=(xx+keys[zi])&65535;if(!(filter[k>>6]&(1ULL<<(k&63))))continue;
     const auto& [z,w]=itz->second[zi];
     V y={x[0]+z[0],x[1]+z[1],x[2]+z[2]};auto hit=ys.find(y);
     if(hit!=ys.end()){
      std::cout<<d;for(auto u:{v,hit->second,w})for(auto n:u)std::cout<<" "<<n;
      std::cout<<std::endl;found=true;break;
     }
    }if(found)break;}if(found)break;
   }if(found)break;
  }
  std::cerr<<"done "<<d<<" "<<H<<" "<<pairs<<" "<<found<<std::endl;
 }
}
