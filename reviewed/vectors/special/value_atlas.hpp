// Complete gap signature at all rational points, in the order infinity, 0,...,p-1.
// Include only with compile-time FIELD_PRIME and ROOT_DEGREE.
#include <unordered_map>
using Values=std::array<int,p+1>;
struct Frame { Matrix matrix; Values point, weight; };
struct Chart { int frame, scalar; };
std::vector<Frame> frames;
std::unordered_map<uint32_t,Chart> chart_of;
std::vector<Values> signatures;
std::vector<int> scalars;
std::vector<Values> value_classes;
std::vector<std::vector<int>> members;
std::unordered_map<uint32_t,int> class_index;
uint32_t key(Values v) {
    uint32_t n=0; for(int t:v) n=(n<<3)+t; return n;
}
Values values(const Gap& f) {
    Values v{}; v[0]=f[0];
    for(int t=0;t<p;t++) for(int c:f) v[t+1]=(v[t+1]*t+c)%p;
    return v;
}
void make_frames() {
    for(int k=1;k<p;k++) {
        if(std::none_of(scalars.begin(),scalars.end(),[k](int j){return power(j,3)==power(k,3);}))
            scalars.push_back(k);
    }
    for(int n=0;n<p*p*p*p;n++) {
        Matrix m{}; int z=n;
        for(int& x:m) {x=z%p;z/=p;}
        if(!mod(m[0]*m[3]-m[1]*m[2])) continue;
        if(*std::find_if(m.begin(),m.end(),[](int c){return c!=0;})!=1) continue;
        Frame f{}; f.matrix=m;
        for(int i=0;i<=p;i++) {
            int x=i?mod(m[0]*(i-1)+m[1]):m[0];
            int y=i?mod(m[2]*(i-1)+m[3]):m[2];
            f.point[i]=y?1+mod(x*inverse[y]):0;
            f.weight[i]=power(y?y:x,3*degree);
        }
        frames.push_back(f);
    }
    assert(frames.size()==size_t(p*(p*p-1)));
}
void make_charts(Values& v,const std::vector<int>& alphabet,int place) {
    if(place<=p) {
        for(int c:alphabet) {v[place]=c;make_charts(v,alphabet,place+1);}
        return;
    }
    if(chart_of.count(key(v))) return;
    signatures.push_back(v);
    for(size_t n=0;n<frames.size();n++) for(int k:scalars) {
        Values w{};
        for(int i=0;i<=p;i++)
            w[i]=mod(frames[n].weight[i]*v[frames[n].point[i]]*power(k,3));
        chart_of.emplace(key(w),Chart{int(n),k});
    }
}
constexpr int split_dim=(degree>=8 || (p==7 && degree>=7) ? 3 : 2);
constexpr int split_count=split_dim==3 ? p*p*p : p*p;
std::vector<uint16_t> split_keys;
int split_key(int id) {return split_keys[id];}
int diff_key(int x,int y) {
    int a=mod(x%p-y%p)+p*mod(x/p%p-y/p%p);
    return split_dim==2 ? a : a+p*p*mod(x/(p*p)-y/(p*p));
}
struct Block { int value; size_t begin,end; };
std::vector<std::vector<Block>> blocks;
void make_classes() {
    associate.resize(count_roots);split_keys.resize(count_roots);
    // Linear forms on cubic coefficients split the large signature packets.
    uint32_t seed=1;
    std::array<Gap,split_dim> weights{};
    for(auto& row:weights) for(auto& x:row) {
        seed=1664525u*seed+1013904223u;x=(seed>>16)%p;
    }
    for(int id=1;id<count_roots;id++) {
        int rep=id;
        for(int phase=2;phase<p;phase++) if(power(phase,3)==1)
            rep=std::min(rep,number(scaled(roots[id],phase)));
        associate[id]=rep;
        if(id!=rep) continue;
        int tag=0;
        for(auto row:weights) {
            int v=0;for(int j=0;j<length;j++) v+=row[j]*cubes[id][j];
            tag=tag*p+mod(v);
        }
        split_keys[id]=tag;
        Values v=values(cubes[id]);
        auto [it,inserted]=class_index.emplace(key(v),members.size());
        if(inserted) {value_classes.push_back(v);members.emplace_back();}
        members[it->second].push_back(id);
    }
    for(int id=0;id<count_roots;id++) negative[id]=associate[negative[id]];
    blocks.resize(members.size());
    for(size_t k=0;k<members.size();k++) {
        auto& m=members[k];
        std::sort(m.begin(),m.end(),[](int a,int b){return split_key(a)<split_key(b);});
        for(size_t i=0,j;i<m.size();i=j) {
            for(j=i+1;j<m.size() && split_key(m[i])==split_key(m[j]);j++) {}
            blocks[k].push_back({split_key(m[i]),i,j});
        }
    }
}
void value_census() {
    static_assert(p==5 || p==7);
    constexpr int free_coeff=std::max(0,std::min(3*degree-p,64/lane));
    make_frames();make_classes();
    std::set<int> alphabet;
    for(int a=0;a<p;a++) for(int b=0;b<p;b++) alphabet.insert(mod(power(a,3)-power(b,3)));
    Values tmp{};
    make_charts(tmp,std::vector<int>(alphabet.begin(),alphabet.end()),0);
    packed.assign(count_roots,0);
    for(int i=1;i<=free_coeff;i++) guards=(guards<<lane)+(1u<<(lane-1));
    for(int id=0;id<count_roots;id++) for(int i=1;i<=free_coeff;i++)
        packed[id]=(packed[id]<<lane)+cubes[id][i];
    for(const Values& v:signatures) {
        ++buckets;
        // Refine large packets by the auxiliary linear projections to bound each sort.
        std::vector<Pair> compatible;
        uint64_t pairs=0;
        for(size_t i=0;i<members.size();i++) {
            Values w{};
            for(int j=0;j<=p;j++) w[j]=mod(value_classes[i][j]-v[j]);
            auto it=class_index.find(key(w));
            if(it==class_index.end()) continue;
            compatible.push_back({int(i),it->second});
            pairs+=members[i].size()*members[it->second].size();
        }
        int splits=pairs>2500000 ? split_count : 1;
        for(int n=0;n<splits;n++) {
            entries.clear();
            auto add=[&](int a,int b) {
                ++raw_pairs;
                if(a>negative[b] || line_id[a]==line_id[b]) return;
                uint64_t diff=guards+packed[a]-packed[b];
                uint64_t borrow=((~diff)&guards)>>(lane-1);
                entries.push_back({(diff&~guards)-borrow*((1<<(lane-1))-p),a,b});
            };
            for(auto [i,k]:compatible) {
                if(splits==1) {
                    for(int a:members[i]) for(int b:members[k]) add(a,b);
                    continue;
                }
                for(const auto& x:blocks[i]) {
                    int wanted=diff_key(x.value,n);
                    const auto& bb=blocks[k];
                    auto it=std::lower_bound(bb.begin(),bb.end(),wanted,
                                             [](const Block& y,int t){return y.value<t;});
                    if(it==bb.end() || it->value!=wanted) continue;
                    for(size_t m=x.begin;m<x.end;m++) for(size_t t=it->begin;t<it->end;t++)
                        add(members[i][m],members[k][t]);
                }
            }
            collect();
        }
    }
}
std::vector<Pair> all_pairs(int a,int b) {
    auto g=difference(a,b);
    auto chart=chart_of.at(key(values(g)));
    Matrix m=frames[chart.frame].matrix, back=invert(m);
    auto change_id=[](int id,Matrix m,int scale) {return number(scaled(change(roots[id],m),scale));};
    Gap canonical=difference(change_id(a,back,inverse[chart.scalar]),change_id(b,back,inverse[chart.scalar]));
    auto it=families.find(canonical);
    if(it==families.end()) return {};
    std::vector<Pair> out;
    for(auto q:rich[it->second].pairs) {
        for(int& id:q) id=associate[change_id(id,m,chart.scalar)];
        assert(difference(q[0],q[1])==g);
        out.push_back(q);
        out.push_back({negative[q[1]],negative[q[0]]});
    }
    return out;
}
