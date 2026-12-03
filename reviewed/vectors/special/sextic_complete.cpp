// Complete canonical rich gaps and recognize every base-point-free image at 11.
#define SEXTIC_LIBRARY
#include "sextic_census.cpp"
#include <unordered_map>
using Mat=array<int,4>;
using Pair=array<int,2>;
using Grid=array<int,9>;
using Equiv=array<array<uint8_t,7>,7>;
using Key=array<uint8_t,19>;
using Poly=vector<int>;
const Mat identity={1,0,0,1};
Mat product(Mat g,Mat h){return {mod(g[0]*h[0]+g[1]*h[2]),mod(g[0]*h[1]+g[1]*h[3]),
                                 mod(g[2]*h[0]+g[3]*h[2]),mod(g[2]*h[1]+g[3]*h[3])};}
Mat inverse(Mat g){int d=pw(mod(g[0]*g[3]-g[1]*g[2]),9);
    return {mod(d*g[3]),mod(-d*g[1]),mod(-d*g[2]),mod(d*g[0])};}
vector<Equiv> transforms(n4);
Root lag[7];
void make_transforms(){
    int bin[7][7]={};for(int i=0;i<7;i++){bin[i][0]=bin[i][i]=1;for(int j=1;j<i;j++)bin[i][j]=mod(bin[i-1][j-1]+bin[i-1][j]);}
    for(int k=0;k<n4;k++){
        Mat g=digits<4>(k);if(!mod(g[0]*g[3]-g[1]*g[2]))continue;
        auto& m=transforms[k];
        for(int j=0;j<7;j++)for(int l=0;l<=j;l++)for(int t=0;t<=6-j;t++){
            m[j][l+t]=mod(m[j][l+t]+bin[j][l]*bin[6-j][t]*pw(g[0],l)*pw(g[1],j-l)*pw(g[2],t)*pw(g[3],6-j-t));
        }
    }
    for(int i=0;i<7;i++){
        lag[i][0]=1;int n=0,v=1;
        for(int j=0;j<7;j++)if(i!=j){
            for(int t=++n;t>=0;t--)lag[i][t]=mod((t?lag[i][t-1]:0)-j*lag[i][t]);
            v=mod(v*(i-j));
        }
        for(int& x:lag[i])x=mod(x*pw(v,9));
    }
}
Root change(int id,Mat g,int scale){
    auto r=digits<7>(id);auto& m=transforms[number(g)];Root out{};
    for(int j=0;j<7;j++)for(int k=0;k<7;k++)out[k]+=r[j]*m[j][k];
    for(int& x:out)x=mod(x*scale);return out;
}
Gap difference(Root a,Root b){
    auto f=cube(a),g=cube(b);for(int i=0;i<19;i++)f[i]=mod(f[i]-g[i]);return f;
}
Key compact(const Gap& f){Key k{};copy(f.begin(),f.end(),k.begin());return k;}
struct Hash {size_t operator()(const Key& k)const {
    uint64_t a,b;memcpy(&a,k.data(),8);memcpy(&b,k.data()+8,8);
    return hash64(a+hash64(b)+uint64_t(k[16]+13*k[17]+169*k[18])*UINT64_C(0x9e3779b97f4a7c15));
}};
struct Frame {int sector=0;Mat m=identity;int k=1;};
Frame centre[n3],extra[3][n4];
array<array<Gap,4>,3> projected;
unordered_map<Key,vector<Pair>,Hash> rich;
void read_maps(const char* charts,const char* maps){
    FILE* fp=fopen(charts,"r");assert(fp);
    for(int i=0;i<3;i++){
        char name[16];int n;assert(fscanf(fp,"%15s%d",name,&n)==2);
        for(int j=0;j<7;j++)for(int l=0;l<19;l++) {
            int t;assert(fscanf(fp,"%d",&t)==1);if(j>=3)projected[i][j-3][l]=t;
        }
        for(int j=0;j<12+7*n;j++){int t;assert(fscanf(fp,"%d",&t)==1);}
    }
    fclose(fp);fp=fopen(maps,"r");assert(fp);
    char type;int id,i,k;Mat g{};
    while(fscanf(fp," %c%d%d%d%d%d%d%d",&type,&id,&i,&g[0],&g[1],&g[2],&g[3],&k)==8){
        (type=='C'?centre[id]:extra[i][id])=Frame{i,inverse(g),pw(k,9)};
    }
    fclose(fp);
}
Frame normalize_gap(int a,int b,Gap& f){
    int q=(f[8]*p+f[9])*p+f[10];
    Frame frame;
    if(q){
        frame=centre[q];auto g=difference(change(a,frame.m,frame.k),change(b,frame.m,frame.k));
        int code=0;
        for(auto& row:projected[frame.sector]){
            int sum=0;for(int j=0;j<19;j++)sum+=row[j]*g[j];code=code*p+mod(sum);
        }
        auto end=extra[frame.sector][code];
        frame.m=product(frame.m,end.m);frame.k=mod(frame.k*end.k);
    }else{
        Mat m=identity;
        for(int t=0;!f[18];t++){assert(t<p);m={t,1,1,0};f=difference(change(a,m,1),change(b,m,1));}
        frame.k=pw(f[18],3);int shift=mod(-f[17]*pw(mod(18*f[18]),9));
        m=product(m,{1,shift,0,1});f=difference(change(a,m,frame.k),change(b,m,frame.k));
        assert(f[18]==1 && !f[17]);
        Pair best={f[16],f[15]};int choice=1;
        for(int z=2;z<p;z++){
            Pair t={mod(f[16]*pw(z,2)),mod(f[15]*pw(z,3))};
            if(t<best){best=t;choice=z;}
        }
        frame.m=product(m,{1,0,0,choice});
    }
    f=difference(change(a,frame.m,frame.k),change(b,frame.m,frame.k));
    return frame;
}
vector<Pair> all_pairs(int a,int b){
    Gap f=difference(digits<7>(a),digits<7>(b));auto frame=normalize_gap(a,b,f);
    auto it=rich.find(compact(f));if(it==rich.end())return {};
    Mat back=inverse(frame.m);int scale=pw(frame.k,9);
    vector<Pair> out;
    for(auto q:it->second){
        auto x=change(q[0],back,scale),y=change(q[1],back,scale);
        out.push_back({number(x),number(y)});out.push_back({scale_id(y,10),scale_id(x,10)});
    }
    return out;
}
int cube_root(const Gap& f){
    Root r{};
    for(int i=0;i<7;i++){
        int v=0;for(int j=18;j>=0;j--)v=mod(v*i+f[j]);int k=pw(v,7);
        for(int j=0;j<7;j++)r[j]+=k*lag[i][j];
    }
    for(int& x:r)x=mod(x);return cube(r)==f ? number(r) : 0;
}
void trim(Poly& a){while(!a.empty()&&!a.back())a.pop_back();}
Poly gcd(Poly a,Poly b){trim(a);trim(b);while(!b.empty()){
    int inv=pw(b.back(),9);
    while(a.size()>=b.size()){int k=a.size()-b.size(),c=mod(a.back()*inv);
        for(size_t j=0;j<b.size();j++)a[j+k]=mod(a[j+k]-c*b[j]);trim(a);}
    swap(a,b);
}return a;}
bool basefree(const array<Root,9>& r){
    bool infinity=false;Poly h;
    for(auto& a:r){infinity|=a[6]!=0;if(h.size()!=1)h=gcd(h,Poly(a.begin(),a.end()));}
    return infinity && h.size()==1;
}
bool same_shape_ratio(const Gap& a,const Gap& b){
    int i=0;while(i<19 && !a[i])++i;
    assert(i<19);
    for(int j=0;j<19;j++)if(mod(a[i]*b[j]-b[i]*a[j]))return false;
    return true;
}
bool plane_conic(const array<Root,9>& grid){
    for(int tr=0;tr<2;tr++)for(int i=0;i<3;i++)for(int sign:{5,6}){
        auto at=[&](int row,int j){return grid[tr?3*j+row:3*row+j];};
        Root s{},y[3]{};bool ok=true;
        for(int k=0;k<7 && ok;k++){
            for(int j=0;j<3;j++)s[k]+=at(i,j)[k];s[k]=mod(4*s[k]);
            for(int j=0;j<3;j++)y[j][k]=mod(at(i,j)[k]-s[k]);
            for(int j=0;j<3;j++){
                int w=mod((y[(j+1)%3][k]-y[(j+2)%3][k])*pw(sign,9));
                ok&=at((i+1)%3,j)[k]==mod(-s[k]+w) && at((i+2)%3,j)[k]==mod(-s[k]-w);
            }
        }
        if(!ok)continue;
        array<int,13> eq{};
        for(int j=0;j<7;j++)for(int k=0;k<7;k++)
            eq[j+k]+=3*s[j]*s[k]+y[0][j]*y[0][k]+y[0][j]*y[1][k]+y[1][j]*y[1][k];
        if(all_of(eq.begin(),eq.end(),[](int j){return !mod(j);}))return true;
    }
    return false;
}
int main(int argc,char** argv){
    assert(argc>=4);make_transforms();read_maps(argv[1],argv[2]);
    for(int arg=3;arg<argc;arg++){
        FILE* fp=fopen(argv[arg],"r");assert(fp);int n;
        while(fscanf(fp,"%d",&n)==1){
            vector<Pair> reps(n);
            for(auto& v:reps)assert(fscanf(fp,"%d%d",&v[0],&v[1])==2);
            auto key=compact(difference(digits<7>(reps[0][0]),digits<7>(reps[0][1])));
            for(auto q:reps)assert(key==compact(difference(digits<7>(q[0]),digits<7>(q[1]))));
            assert(rich.emplace(key,move(reps)).second);
        }
        fclose(fp);
    }
    // Check lookup both in the stored chart and in an independent source frame.
    for(const auto& item:rich) for(Mat m: {identity,Mat{2,3,1,1}}) {
        const int k=m==identity ? 1 : 7;
        auto move_pair=[&](Pair q){return Pair{number(change(q[0],m,k)),number(change(q[1],m,k))};};
        auto q=move_pair(item.second.front());
        auto found=all_pairs(q[0],q[1]);
        assert(found.size()==2*item.second.size());
        for(auto original:item.second) {
            auto t=move_pair(original);
            assert(find(found.begin(),found.end(),t)!=found.end());
        }
    }
    uint64_t triples=0,completed=0,based=0,conic=0,other=0;
    for(const auto& item:rich){
        auto& pairs=item.second;
        vector<Pair> lines;for(auto q:pairs)lines.push_back({projective(q[0]),projective(q[1])});
        auto disjoint=[&](int i,int j){auto a=lines[i],b=lines[j];return a[0]!=b[0]&&a[0]!=b[1]&&a[1]!=b[0]&&a[1]!=b[1];};
        for(size_t i=0;i<pairs.size();i++)for(size_t j=0;j<i;j++)if(disjoint(i,j))for(size_t k=0;k<j;k++)if(disjoint(i,k)&&disjoint(j,k)){
            ++triples;
            // Reversing all three pairs is the signed exchange of the first two rows.
            for(int second=0;second<2;second++){
                Grid g{};g[0]=pairs[i][0];g[3]=pairs[i][1];auto q=pairs[j];
                if(second)q={scale_id(digits<7>(q[1]),10),scale_id(digits<7>(q[0]),10)};
                g[1]=q[0];g[4]=q[1];
                for(auto last:all_pairs(g[0],g[1])){
                    int u=projective(last[0]),v=projective(last[1]);bool ok=true;
                    for(auto w:{lines[i],lines[j],lines[k]})for(int z:w)ok&=z!=u && z!=v;
                    if(!ok)continue;
                    g[6]=last[0];g[7]=last[1];
                    auto h=difference(digits<7>(g[6]),digits<7>(g[0]));
                    for(int third=0;third<2;third++){
                        auto t=pairs[k];if(third)t={scale_id(digits<7>(t[1]),10),scale_id(digits<7>(t[0]),10)};
                        g[2]=t[0];g[5]=t[1];auto f=cube(digits<7>(g[2]));
                        for(int z=0;z<19;z++)f[z]=mod(f[z]+h[z]);g[8]=cube_root(f);
                        if(!g[8])continue;int w=projective(g[8]);
                        if(w==u||w==v)continue;
                        bool distinct=true;for(auto q:{lines[i],lines[j],lines[k]})for(int z:q)distinct&=w!=z;
                        if(!distinct)continue;
                        completed++;array<Root,9> roots{};for(int z=0;z<9;z++)roots[z]=digits<7>(g[z]);
                        if(!basefree(roots)){based++;continue;}
                        for(int row=1;row<3;row++)for(int col=1;col<3;col++)
                            assert(difference(roots[0],roots[col])==difference(roots[3*row],roots[3*row+col]));
                        assert(!same_shape_ratio(difference(roots[0],roots[1]),difference(roots[0],roots[2])));
                        assert(!same_shape_ratio(difference(roots[0],roots[3]),difference(roots[0],roots[6])));
                        if(plane_conic(roots))conic++;
                        else {other++;for(int z=0;z<9;z++)printf("%d%c",g[z],z==8?'\n':' ');}
                    }
                }
            }
        }
    }
    fprintf(stderr,"rich=%zu triples=%lu completions=%lu based=%lu conic=%lu other=%lu\n",rich.size(),triples,completed,based,conic,other);
}
