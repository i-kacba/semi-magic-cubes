// Binary forms in descending powers of x. The default builds the section 21 census.
#ifndef ROOT_DEGREE
#define ROOT_DEGREE 4
#endif
constexpr int degree=ROOT_DEGREE, size=degree+1, length=3*degree+1;
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>

using Root = std::array<uint8_t,size>;
using Gap = std::array<uint8_t,length>;
using Pair = std::array<int,2>;
using Triple = std::array<int,3>;
using Grid = std::array<int,9>;
#ifdef FIELD_PRIME
constexpr int p=FIELD_PRIME, lane=(p>7 ? 5 : 4);
std::vector<uint64_t> packed;
uint64_t guards;
#else
int p;
#endif
int count_roots, bin[length][length];
std::vector<int> inverse, line_id, negative, associate;
std::vector<Root> roots;
std::vector<Gap> cubes;

int mod(int a) { a %= p; return a<0 ? a+p : a; }
int power(int x,int n) { int r=1; while(n--) r=r*x%p; return r; }

template<class T,size_t N> int number(const std::array<T,N>& v) {
    int r=0; for(int a:v) r=r*p+a; return r;
}
template<class T,size_t N> std::array<T,N> scaled(std::array<T,N> v,int k) {
    for(auto& a:v) a=mod(a*k);
    return v;
}

Gap cube(const Root& a) {
    std::array<int,length> accum{};
    for(int i=0;i<size;i++) for(int j=0;j<size;j++) for(int k=0;k<size;k++) accum[i+j+k]+=a[i]*a[j]*a[k];
    Gap c{}; for(int i=0;i<length;i++) c[i]=accum[i]%p;
    return c;
}

struct Entry { uint64_t tail; int a,b; };
struct Family { Gap gap; std::vector<Pair> pairs; };

std::vector<Entry> entries;
std::vector<Family> rich;
std::map<int,int64_t> histogram;
int64_t raw_pairs=0, disjoint_triples=0, buckets=0;
Gap target{};

bool disjoint(const Entry& u,const Entry& v) {
    for(int a:{u.a,u.b}) for(int b:{v.a,v.b}) if(line_id[a]==line_id[b]) return false;
    return true;
}

void generate(int n, int a, int b, int fa, int fb) {
    if(n==size) {
        ++raw_pairs;
        if(!a || !b || line_id[a]==line_id[b] || a>negative[b]) return;
        #ifdef FIELD_PRIME
        uint64_t diff=guards+packed[a]-packed[b];
        uint64_t borrow=((~diff)&guards)>>(lane-1);
        uint64_t tail=(diff&~guards)-borrow*((1<<(lane-1))-p);
#else
        uint64_t tail=0;
        for(int i=size;i<length;i++) tail=tail*p+mod(cubes[a][i]-cubes[b][i]);
#endif
        entries.push_back({tail,a,b});
        return;
    }
    // a and b are polynomial IDs with all missing low coefficients zero.
    int place=1;
    for(int i=n+1;i<size;i++) place*=p;
    int rhs=mod(target[n]-cubes[a][n]+cubes[b][n]);
    for(int free=0;free<p;free++) {
        int x,y;
        if(fb) { x=free; y=mod((fa*x-rhs)*inverse[fb]); }
        else { y=free; x=mod(rhs*inverse[fa]); }
        generate(n+1,a+x*place,b+y*place,fa,fb);
    }
}

void collect() {
    // A triple must land in a counting-filter bin at least three times.
    // False positives reach the exact sort; no true triple can be discarded.
    if(entries.size()>4096) {
        size_t n=1;while(n<4*entries.size()) n*=2;
        std::vector<uint8_t> filter(n);
        auto index=[&](uint64_t t) {
            t^=t>>30; t*=UINT64_C(0xbf58476d1ce4e5b9); t^=t>>27;
            return t&(n-1);
        };
        for(auto e:entries) {auto& c=filter[index(e.tail)];if(c<3) ++c;}
        entries.erase(std::remove_if(entries.begin(),entries.end(),
            [&](const Entry& e){return filter[index(e.tail)]<3;}),entries.end());
    }
    std::sort(entries.begin(),entries.end(),[](auto u,auto v){return u.tail<v.tail;});
    for(size_t start=0,end;start<entries.size();start=end) {
        for(end=start+1;end<entries.size() && entries[start].tail==entries[end].tail;end++) {}
        if(end-start<3) continue;
        auto record=[&](size_t start,size_t end) {
        bool useful=false;
        for(size_t i=start;i<end;i++) for(size_t j=start;j<i;j++) if(disjoint(entries[i],entries[j]))
            for(size_t k=start;k<j;k++) if(disjoint(entries[i],entries[k]) && disjoint(entries[j],entries[k])) {
                ++disjoint_triples; useful=true;
            }
        if(!useful) return;
        Family family{};
        for(int i=0;i<length;i++) family.gap[i]=mod(cubes[entries[start].a][i]-cubes[entries[start].b][i]);
        for(size_t i=start;i<end;i++) family.pairs.push_back({entries[i].a,entries[i].b});
        histogram[family.pairs.size()]++;
        rich.push_back(std::move(family));
        };
#if defined(VALUE_ATLAS)
        if constexpr((3*degree-p)*lane>64) {
            auto gap_at=[](const Entry& e) {
                Gap f{};for(int j=0;j<length;j++) f[j]=mod(cubes[e.a][j]-cubes[e.b][j]);
                return f;
            };
            std::sort(entries.begin()+start,entries.begin()+end,[&](auto u,auto v){return gap_at(u)<gap_at(v);});
            for(size_t i=start,j;i<end;i=j) {
                auto f=gap_at(entries[i]);
                for(j=i+1;j<end && gap_at(entries[j])==f;j++) {}
                if(j-i>=3) record(i,j);
            }
        } else
#endif
        record(start,end);
    }
}

void bucket() {
    entries.clear(); ++buckets;
    const int place=count_roots/p;
    for(int a=0;a<p;a++) for(int b=0;b<p;b++) if(mod(a*a*a-b*b*b)==1)
        generate(1,a*place,b*place,3*a*a%p,3*b*b%p);
    collect();
}

void quartic_census() {
    target[0]=1;
    for(int i=0;i<p;i++) for(int j=0;j<p;j++) for(int k=0;k<p;k++) {
        Triple q={i,j,k}, best=q;
        for(int t=1;t<p;t++) best=std::min(best,Triple{i*power(t,2)%p,j*power(t,3)%p,k*power(t,4)%p});
        if(q!=best) continue;
        target[2]=i; target[3]=j; target[4]=k;
        bucket();
    }
}

void init() {
    for(int i=0;i<length;i++) { bin[i][0]=bin[i][i]=1; for(int j=1;j<i;j++) bin[i][j]=(bin[i-1][j-1]+bin[i-1][j])%p; }
    count_roots=1; for(int j=0;j<size;j++) count_roots*=p;
    inverse.resize(p);
    for(int t=1;t<p;t++) inverse[t]=power(t,p-2);
    roots.resize(count_roots); cubes.resize(count_roots); line_id.resize(count_roots); negative.resize(count_roots);
#if defined(FIELD_PRIME) && !defined(VALUE_ATLAS)
    static_assert(2*degree*lane<=64);
    packed.resize(count_roots);
    for(int i=size;i<length;i++) guards=(guards<<lane)+(1u<<(lane-1));
#endif
    for(int id=0;id<count_roots;id++) {
        int z=id;
        Root& a=roots[id];
        for(int j=degree;j>=0;j--) { a[j]=z%p; z/=p; }
        cubes[id]=cube(a);
#if defined(FIELD_PRIME) && !defined(VALUE_ATLAS)
        for(int i=size;i<length;i++) packed[id]=(packed[id]<<lane)+cubes[id][i];
#endif
        negative[id]=number(scaled(a,-1));
        for(int c:a) if(c) { line_id[id]=number(scaled(a,inverse[c])); break; }
    }
}

struct PrefixChart { int shift, stretch; };
std::vector<PrefixChart> charts;
int prefix_id(const Gap& f) {
    int id=0; for(int i=1;i<=degree;i++) id=id*p+f[i];
    return id;
}
void higher_census() {
    const int count=count_roots/p;
    charts.assign(count,{-1,-1});
    for(int id=0;id<count;id++) {
        if(charts[id].stretch!=-1) continue;
        int n=id;
        target[0]=1;
        for(int i=degree;i>=1;i--) { target[i]=n%p; n/=p; }
        for(int u=0;u<p;u++) for(int v=1;v<p;v++) {
            // x -> x+u*y, y -> v*y carries the representative to q.
            Gap q{};
            for(int i=0;i<=degree;i++) for(int j=0;j<=i;j++)
                q[i]=mod(q[i]+target[j]*bin[3*degree-j][i-j]*power(u,i-j)*power(v,j));
            charts[prefix_id(q)]={mod(-u*inverse[v]),inverse[v]};
        }
        bucket();
    }
}

using Matrix = std::array<int,4>;
Matrix product(Matrix a,Matrix b) {
    return {mod(a[0]*b[0]+a[1]*b[2]),mod(a[0]*b[1]+a[1]*b[3]),
            mod(a[2]*b[0]+a[3]*b[2]),mod(a[2]*b[1]+a[3]*b[3])};
}
Matrix invert(Matrix m) {
    int t=inverse[mod(m[0]*m[3]-m[1]*m[2])];
    return {m[3]*t%p,mod(-m[1]*t),mod(-m[2]*t),m[0]*t%p};
}
Root change(Root a,Matrix m) {
    Root out{};
    for(int j=0;j<size;j++) for(int k=0;k<=degree-j;k++) for(int l=0;l<=j;l++)
        out[k+l]=mod(out[k+l]+a[j]*bin[degree-j][k]*bin[j][l]*power(m[0],degree-j-k)*power(m[1],k)*power(m[2],j-l)*power(m[3],l));
    return out;
}
Gap difference(int a,int b) {
    Gap f{};
    for(int i=0;i<length;i++) f[i]=mod(cubes[a][i]-cubes[b][i]);
    return f;
}
std::map<Gap,int> families;
int cube_root(const Gap& f) {
    int k=0;
    while(k<length && !f[k]) ++k;
    if(k==length || k%3) return 0;
    int pivot=1;
    while(pivot<p && power(pivot,3)!=f[k]) ++pivot;
    if(pivot==p) return 0;
    int place=count_roots/p;
    for(int j=0;j<k/3;j++) place/=p;
    int id=pivot*place;
    int inv=inverse[3*pivot*pivot%p];
    for(int i=1;i<=degree-k/3;i++) {
        place/=p;
        id+=place*mod((f[k+i]-cubes[id][k+i])*inv);
    }
    return cubes[id]==f ? (associate.empty()?id:associate[id]) : 0;
}

std::vector<Pair> pointed_pairs(int a,int b) {
    Matrix m={1,0,0,1};
    int u=a,v=b;
    for(int point=0;cubes[u][0]==cubes[v][0];point++) {
        if(point==p) { assert(degree<=p+1); return {}; }
        m={point,1,1,0}; u=number(change(roots[a],m)); v=number(change(roots[b],m));
    }
    Gap f=difference(u,v);
    int scale=1; while(power(scale,3)*f[0]%p!=1) scale++;
    int shift=0,choice=1;
    if(degree==4) {
        shift=mod(-f[1]*inverse[12*f[0]%p]);
        Matrix translated=product(m,{1,shift,0,1});
        f=difference(number(scaled(change(roots[a],translated),scale)),number(scaled(change(roots[b],translated),scale)));
        Triple best={f[2],f[3],f[4]};
        for(int k=2;k<p;k++) {
            Triple q={f[2]*power(k,2)%p,f[3]*power(k,3)%p,f[4]*power(k,4)%p};
            if(q<best) { best=q; choice=k; }
        }
        m=product(translated,{1,0,0,choice});
    } else {
        for(auto& coeff:f) coeff=coeff*power(scale,3)%p;
        auto chart=charts[prefix_id(f)];
        m=product(m,{1,chart.shift,0,chart.stretch});
    }
    f=difference(number(scaled(change(roots[a],m),scale)),number(scaled(change(roots[b],m),scale)));
    const auto it=families.find(f);
    if(it==families.end()) return {};
    m=invert(m);
    std::vector<Pair> out;
    for(Pair pair:rich[it->second].pairs) {
        for(int& id:pair) id=number(scaled(change(roots[id],m),inverse[scale]));
        assert(difference(pair[0],pair[1])==difference(a,b));
        out.push_back(pair); out.push_back({negative[pair[1]],negative[pair[0]]});
    }
    return out;
}

#ifdef VALUE_ATLAS
#include "value_atlas.hpp"
#else
auto& all_pairs=pointed_pairs;
#endif

bool proportional(Gap a,Gap b) {
    int i=0; while(i<length && !a[i]) i++;
    if(i==length) return true;
    for(int j=0;j<length;j++) if(mod(a[i]*b[j]-b[i]*a[j])) return false;
    return true;
}
int rank(const Grid& g) {
    std::array<Root,size> basis{};
    int n=0;
    for(int id:g) {
        Root a=roots[id];
        for(int j=0;j<size;j++) if(a[j]) {
            if(!basis[j][j]) {basis[j]=scaled(a,inverse[a[j]]); n++; break;}
            int f=a[j]; for(int k=j;k<size;k++) a[k]=mod(a[k]-f*basis[j][k]);
        }
    }
    return n;
}
using Poly=std::vector<int>;
void trim(Poly& a) { while(!a.empty() && !a.back()) a.pop_back(); }
Poly gcd(Poly a,Poly b) {
    trim(a); trim(b);
    while(!b.empty()) {
        while(a.size()>=b.size()) {
            int k=a.size()-b.size(), c=a.back()*inverse[b.back()]%p;
            for(size_t j=0;j<b.size();j++) a[k+j]=mod(a[k+j]-c*b[j]);
            trim(a);
        }
        a.swap(b);
    }
    return a;
}
bool basefree(const Grid& g) {
    bool infinity=false;
    Poly h;
    for(int id:g) {
        Root a=roots[id];
        infinity|=a[0]!=0;
        h=gcd(h,Poly(a.rbegin(),a.rend()));
    }
    return infinity && h.size()==1;
}

std::set<Grid> grids;
int64_t completed=0, based=0, constant=0;
void complete() {
    for(size_t i=0;i<rich.size();i++) families[rich[i].gap]=i;
    for(const Family& f:rich) {
        for(size_t i=0;i<f.pairs.size();i++) for(size_t j=0;j<i;j++) for(size_t k=0;k<j;k++) {
            std::array<Pair,3> rows={f.pairs[i],f.pairs[j],f.pairs[k]};
            std::set<int> used;
            for(auto pair:rows) for(int id:pair) used.insert(line_id[id]);
            if(used.size()!=6) continue;
            for(int mask=0;mask<8;mask++) {
                Grid g{};
                for(int l=0;l<3;l++) {
                    Pair q=rows[l];
                    if(mask>>l&1) q={negative[q[1]],negative[q[0]]};
                    g[l]=q[0]; g[3+l]=q[1];
                }
                Gap h=difference(g[0],g[2]);
                for(Pair q:all_pairs(g[0],g[1])) {
                    if(used.count(line_id[q[0]]) || used.count(line_id[q[1]])) continue;
                    Gap w=cubes[q[0]];
                    for(int n=0;n<length;n++) w[n]=mod(w[n]-h[n]);
                    int last=cube_root(w);
                    if(!last) continue;
                    int z=line_id[last];
                    if(used.count(z) || z==line_id[q[0]] || z==line_id[q[1]]) continue;
                    g[6]=q[0];g[7]=q[1];g[8]=last;
                    completed++;
                    if(!basefree(g)) { based++;continue; }
                    if(proportional(h,difference(g[0],g[1])) || proportional(f.gap,difference(g[0],g[6]))) {
                        constant++;continue;
                    }
                    grids.insert(g);
                }
            }
        }
    }
    std::map<int,int> ranks;
    for(auto g:grids) ranks[rank(g)]++;
    printf("completions=%ld based=%ld constant shape=%ld unique=%zu\n",completed,based,constant,grids.size());
    for(auto [r,n]:ranks) printf("root rank %d: %d\n",r,n);
}

std::vector<Grid> permutations;
std::vector<std::vector<int>> multiples;
std::vector<int> normalize;
Grid grid_key(const Grid& g) {
    Grid best{}; best.fill(count_roots);
    for(const Grid& perm:permutations) {
        int k=normalize[g[perm[0]]];
        Grid u{};
        for(int i=0;i<9;i++) {int id=multiples[k][g[perm[i]]];u[i]=associate.empty()?id:associate[id];}
        best=std::min(best,u);
    }
    return best;
}
void orbits() {
    Triple rows={0,1,2};
    do {
        Triple cols={0,1,2};
        do {
            Grid a{},b{};
            for(int i=0;i<3;i++) for(int j=0;j<3;j++) {
                a[3*i+j]=3*rows[i]+cols[j]; b[3*i+j]=3*cols[j]+rows[i];
            }
            permutations.push_back(a); permutations.push_back(b);
        } while(std::next_permutation(cols.begin(),cols.end()));
    } while(std::next_permutation(rows.begin(),rows.end()));
    multiples.resize(p,std::vector<int>(count_roots)); normalize.resize(count_roots);
    for(int id=1;id<count_roots;id++) {
        for(int c:roots[id]) if(c) {normalize[id]=inverse[c]; break;}
        for(int k=1;k<p;k++) multiples[k][id]=number(scaled(roots[id],k));
    }
    std::set<Grid> pool;
    for(const Grid& g:grids) pool.insert(grid_key(g));
    std::vector<Matrix> group;
    for(int a=0;a<p;a++) for(int b=0;b<p;b++) for(int c=0;c<p;c++) for(int d=0;d<p;d++) {
        Matrix m={a,b,c,d};
        if(!mod(a*d-b*c)) continue;
        for(int n:m) if(n) {if(n==1) group.push_back(m); break;}
    }
    assert(group.size()==size_t(p*(p*p-1)));
    while(!pool.empty()) {
        Grid g=*pool.begin();
        for(Matrix m:group) {
            Grid u{};
            for(int i=0;i<9;i++) u[i]=number(change(roots[g[i]],m));
            pool.erase(grid_key(u));
        }
        printf("orbit %d rank %d:",p,rank(g)); for(int id:g) printf(" %d",id); puts("");
    }
}
int main(int argc,char** argv) {
#ifdef FIELD_PRIME
    assert(argc<2 || atoi(argv[1])==p);
#else
    p=argc>1 ? atoi(argv[1]) : 5;
#endif
    init();
#ifdef VALUE_ATLAS
    value_census();
#else
    assert(p==5 || p==11);
    if(degree==4) quartic_census(); else higher_census();
#endif
    printf("p=%d buckets=%ld oriented coefficient pairs=%ld rich gaps=%zu disjoint triples=%ld\n",p,buckets,raw_pairs,rich.size(),disjoint_triples);
    fflush(stdout); complete(); if(!grids.empty()) orbits();
    for(auto [n,total]:histogram) printf("representations=%d gaps=%ld\n",n,total);
}
