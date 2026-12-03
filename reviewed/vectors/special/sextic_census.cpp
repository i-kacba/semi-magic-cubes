// Degree six, p=11. Read the charts from sextic_charts.py, emit all rich strips.
// Coordinates of both binary forms and linear projections run in ascending powers of x.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
using namespace std;
constexpr int p=11, n3=1331, n4=14641, form_count=n3*n4;
using Root=array<int,7>;
using Gap=array<int,19>;
using Target=array<int,7>;
struct Chart { string name;array<Gap,7> L;array<int,12> complement;vector<Target> targets; };
struct Entry { uint64_t tail;int a,b; };
struct Repr { int a,b,la,lb; };
int mod(int x){ x%=p;return x<0?x+p:x;}
int pw(int a,int e){int t=1;while(e--)t=t*a%p;return t;}
template<size_t N> array<int,N> digits(int n){
    array<int,N> v{};for(int& x:v){x=n%p;n/=p;}return v;
}
template<size_t N> int number(const array<int,N>& v){
    int n=0;for(auto i=v.rbegin();i!=v.rend();i++)n=n*p+*i;return n;
}
int scale_id(const Root& v,int k){
    int n=0;for(auto i=v.rbegin();i!=v.rend();i++)n=n*p+*i*k%p;return n;
}
int projective(int n){
    if(!n)return 0;auto v=digits<7>(n);
    for(int x:v)if(x)return scale_id(v,pw(x,9));return 0;
}
Gap cube(const Root& a){
    Gap g{};array<int,13>s{};
    for(int i=0;i<7;i++)for(int j=0;j<7;j++)s[i+j]+=a[i]*a[j];
    for(int i=0;i<13;i++)for(int j=0;j<7;j++)g[i+j]+=s[i]*a[j];
    for(int& x:g)x%=p;return g;
}
vector<uint32_t> start,ids;
vector<uint64_t> tails;
uint64_t guards;
template<class F> void cells(const Chart& ch,F visit){
    for(int n=1;n<form_count;n++){
        auto v=digits<7>(n);
        if(*find_if(v.begin(),v.end(),[](int x){return x;})!=1)continue;
        Gap g=cube(v);Target coord{};
        for(int i=0;i<7;i++){
            int t=0;for(int j=0;j<19;j++)t+=ch.L[i][j]*g[j];coord[i]=t%p;
        }
        for(int k=1;k<p;k++){
            int z=pw(k,3);
            // Low four digits encode the four extra coordinates; high three the central ones.
            int key=0;for(int j=2;j>=0;j--)key=key*p+coord[j]*z%p;
            for(int j=6;j>=3;j--)key=key*p+coord[j]*z%p;
            visit(key,v,k,z,g);
        }
    }
}
void prepare(const Chart& ch){
    start.assign(form_count+1,0);
    cells(ch,[&](int key,const Root&,int,int,const Gap&){++start[key+1];});
    for(int i=1;i<=form_count;i++)start[i]+=start[i-1];
    assert(start[form_count]==form_count-1);
    ids.resize(form_count-1);tails.resize(form_count-1);
    // Fill backwards, reusing the starts array as the insertion cursor.
    cells(ch,[&](int key,const Root& v,int k,int z,const Gap& g){
        auto pos=--start[key+1];uint64_t t=0;
        for(int j:ch.complement)t=(t<<5)+(z*g[j]%p);
        tails[pos]=t;ids[pos]=scale_id(v,k);
    });
    for(int i=0;i<form_count;i++)start[i]=start[i+1];
    start[form_count]=form_count-1;
}
template<size_t N> int subtract(int a,const array<int,N>& t){
    auto v=digits<N>(a);for(size_t i=0;i<N;i++)v[i]=mod(v[i]-t[i]);return number(v);
}
vector<int> neg3(n3),neg4(n4);
struct Matching {
    int b3[n3],b4[n4];
    Matching(const Target& t){
        array<int,3>a={t[0],t[1],t[2]};array<int,4>b={t[3],t[4],t[5],t[6]};
        for(int i=0;i<n3;i++)b3[i]=subtract(i,a);
        for(int i=0;i<n4;i++)b4[i]=subtract(i,b);
    }
    template<class F> void scan(F visit) const {
        for(int x=0;x<n3;x++){
            int y=b3[x];if(x>neg3[y])continue;
            int first=x*n4,second=y*n4;
            for(int i=0;i<n4;i++){
                int j=b4[i];if(x==neg3[y] && i>neg4[j])continue;
                int a=first+i,b=second+j;
                for(uint32_t u=start[a];u<start[a+1];u++){
                    uint64_t leading=guards+tails[u];
                    for(uint32_t v=start[b];v<start[b+1];v++){
                        uint64_t w=leading-tails[v];
                        uint64_t key=(w&~guards)-5*(((~w)&guards)>>4);
                        visit(key,u,v);
                    }
                }
            }
        }
    }
};
uint64_t hash64(uint64_t t){t^=t>>30;t*=UINT64_C(0xbf58476d1ce4e5b9);return t^(t>>27);}
uint64_t visited=0,nrich=0,ntriples=0;
void collect(vector<Entry>& e){
    sort(e.begin(),e.end(),[](const auto& a,const auto& b){return a.tail<b.tail;});
    for(size_t i=0,j;i<e.size();i=j){
        for(j=i+1;j<e.size() && e[j].tail==e[i].tail;j++){}
        if(j-i<3)continue;
        vector<Repr> pairs;
        for(size_t k=i;k<j;k++){
            int a=e[k].a,b=e[k].b,aa=projective(a),bb=projective(b);
            if(!aa || !bb || aa==bb)continue;
            int nb=scale_id(digits<7>(b),p-1);
            // Matching eliminated one orientation except when both projected pairs agree.
            if(any_of(pairs.begin(),pairs.end(),[&](Repr r){return r.a==nb && r.b==scale_id(digits<7>(a),p-1);}))continue;
            pairs.push_back({a,b,aa,bb});
        }
        auto disjoint=[](Repr u,Repr v){return u.la!=v.la && u.la!=v.lb && u.lb!=v.la && u.lb!=v.lb;};
        int triples=0;
        for(size_t k=0;k<pairs.size();k++)for(size_t l=0;l<k;l++)if(disjoint(pairs[k],pairs[l]))
            for(size_t m=0;m<l;m++)if(disjoint(pairs[k],pairs[m]) && disjoint(pairs[l],pairs[m]))triples++;
        if(triples){
            ++nrich;ntriples+=triples;printf("%zu",pairs.size());
            for(auto r:pairs)printf(" %d %d",r.a,r.b);putchar('\n');
        }
    }
}
void run(const Chart& ch,int from,int to){
    prepare(ch);
    constexpr uint32_t mask=(1u<<24)-1;
    vector<uint8_t> filter(mask+1);vector<Entry> e;
    to=min(to,(int)ch.targets.size());
    for(int n=from;n<to;n++){
        Matching m(ch.targets[n]);
        fill(filter.begin(),filter.end(),0);
        uint64_t pairs=0;
        m.scan([&](uint64_t key,int,int){auto& c=filter[hash64(key)&mask];if(c<3)++c;++pairs;});
        visited+=pairs;
        // An unusually large singular projection is processed in disjoint hash slices.
        int slices=1;while(pairs>uint64_t(slices)*18000000)slices*=2;
        for(int s=0;s<slices;s++){
            e.clear();
            m.scan([&](uint64_t key,int u,int v){
                auto h=hash64(key);
                if(int(h>>32 & (slices-1))==s && filter[h&mask]>=3)e.push_back({key,int(ids[u]),int(ids[v])});
            });
            collect(e);
        }
        if((n+1)%100==0)fprintf(stderr,"%s %d/%d\n",ch.name.c_str(),n+1,to);
    }
    fprintf(stderr,"%s [%d,%d), cumulative pairs %lu rich %lu triples %lu\n",ch.name.c_str(),from,to,visited,nrich,ntriples);
}
#ifndef SEXTIC_LIBRARY
int main(int argc,char** argv){
    for(int i=0;i<n3;i++){auto a=digits<3>(i);for(int& x:a)x=mod(-x);neg3[i]=number(a);}
    for(int i=0;i<n4;i++){auto a=digits<4>(i);for(int& x:a)x=mod(-x);neg4[i]=number(a);}
    for(int i=0;i<12;i++)guards=(guards<<5)+16;
    char name[16];int n;
    while(scanf("%15s%d",name,&n)==2){
        Chart ch;ch.name=name;ch.targets.resize(n);
        for(auto& row:ch.L)for(int& x:row)assert(scanf("%d",&x)==1);
        for(int& x:ch.complement)assert(scanf("%d",&x)==1);
        for(auto& t:ch.targets)for(int& x:t)assert(scanf("%d",&x)==1);
        if(argc<2 || ch.name==argv[1])
            run(ch,argc>2?atoi(argv[2]):0,argc>3?atoi(argv[3]):n);
    }
}

#endif
