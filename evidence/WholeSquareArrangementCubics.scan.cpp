#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Mask = unsigned;
constexpr Mask full = 511;
using Coeff = std::array<int,4>;
const std::array<Coeff,16> coefficients{{
    {}, {1,0,0,0}, {0,1,0,0}, {1,1,0,0},
    {0,0,1,0}, {}, {0,1,1,0}, {1,2,1,0},
    {0,0,0,1}, {}, {}, {}, {0,0,1,1}, {}, {0,1,2,1}, {1,3,3,1}
}};
const std::array<unsigned,10> types{1,2,3,4,6,7,8,12,14,15};
constexpr int rect[4][4]{{0,1,3,4},{0,2,3,5},{0,1,6,7},{0,2,6,8}};
using Form = std::array<unsigned,9>;
using Row = std::array<int64_t,9>;
using Rows = std::vector<Row>;

std::vector<Mask> zeros() {
    std::vector<Mask> result{0,full};
    for (Mask rr=1; rr<8; ++rr) for (Mask cc=1; cc<8; ++cc) {
        Mask v=0;
        for (int i=0; i<3; ++i) if ((rr>>i)&1) v |= cc<<(3*i);
        if (v!=full) result.push_back(v);
    }
    return result;
}

Rows equations(const Form& forms) {
    Rows result;
    for (int dim=0; dim<4; ++dim) for (const auto& corners : rect) {
        Row r{};
        for (int k=0; k<4; ++k) r[corners[k]] = (k==0 || k==3 ? 1 : -1)*coefficients[forms[corners[k]]][dim];
        result.push_back(r);
    }
    return result;
}

Row cancel(int i, const Row& p, const Row& q) {
    Row r{};
    int64_t common=0;
    for (int j=0; j<9; ++j) {
        const __int128 z=static_cast<__int128>(p[i])*q[j]-static_cast<__int128>(q[i])*p[j];
        if(z<=INT64_MIN || z>INT64_MAX) throw std::overflow_error("row coefficient");
        r[j]=static_cast<int64_t>(z);
        common=std::gcd(common,r[j]);
    }
    if(common>1) for (auto& x : r) x/=common;
    return r;
}

void reduce(Rows& rows) {
    size_t k=0;
    for (int i=0; i<9; ++i) {
        size_t next=k;
        while(next<rows.size() && rows[next][i]==0) ++next;
        if(next==rows.size()) continue;
        std::swap(rows[k],rows[next]);
        for (size_t j=0; j<rows.size(); ++j) if(j!=k && rows[j][i]!=0) rows[j]=cancel(i,rows[k],rows[j]);
        ++k;
    }
    rows.resize(k);
}

bool obstruction(const Row& r, const Form& types) {
    int i=-1,j=-1;
    bool nonnegative=true, nonpositive=true;
    for(int k=0;k<9;++k){
        if(r[k]>0) nonpositive=false;
        if(r[k]<0) nonnegative=false;
        if(r[k]!=0){
            if(i==-1) i=k;
            else if(j==-1) j=k;
            else i=-2;
        }
    }
    if(nonnegative!=nonpositive) return true;
    return i>=0 && j>=0 && types[i]==types[j] && r[i]+r[j]==0;
}

bool local_reject(unsigned a, unsigned b, unsigned c, unsigned d) {
    Form forms{a,b,c,d,0,0,0,0,0};
    Rows rows;
    for(int k=0;k<4;++k){
        Row r{};
        r[0]=coefficients[a][k]; r[1]=-coefficients[b][k];
        r[2]=-coefficients[c][k]; r[3]=coefficients[d][k];
        rows.push_back(r);
    }
    reduce(rows);
    for(const auto& r:rows) if(obstruction(r,forms)) return true;
    for(const auto& p:rows) for(const auto& q:rows) for(int i=0;i<4;++i)
        if(p[i] && q[i] && obstruction(cancel(i,p,q),forms)) return true;
    return false;
}

int main(){
    bool allowed[16][16][16][16]{};
    size_t local_count=0, matched_count=0;
    for(auto a:types) for(auto b:types) for(auto c:types) for(auto d:types)
        {
            matched_count += ((a|d)==(b|c));
            local_count += allowed[a][b][c][d] = !local_reject(a,b,c,d);
            if(allowed[a][b][c][d] && a<=d && b<=c && std::array{a,d}<=std::array{b,c})
                std::cout << "Local canonical: " << a << ',' << d << " = " << b << ',' << c << '\n';
        }
    std::cout << "Local patterns passed: " << local_count << "; opposite supports match: " << matched_count << '\n';
    int locally_survived=0, support_survived=0;
    const auto masks=zeros();
    int counts[4]{};
    for(Mask a:masks) for(Mask b:masks) for(Mask c:masks) for(Mask d:masks){
        if((a&b&c&d)!=0 || a==0 || d==0 || a==full || d==full) continue;
        Form forms{};
        bool possible=true;
        for(int i=0; i<9; ++i){
            const unsigned t=15^(((a>>i)&1) | (((b>>i)&1)<<1) | (((c>>i)&1)<<2) | (((d>>i)&1)<<3));
            if(t==0 || t==5 || t==9 || t==10 || t==11 || t==13){possible=false;break;}
            forms[i]=t;
        }
        if(!possible) continue;
        ++counts[0];
        bool pass=true, matching=true;
        for(int i=0;i<3;++i) for(int k=i+1;k<3;++k)
            for(int j=0;j<3;++j) for(int l=j+1;l<3;++l)
            {
                const auto a=forms[3*i+j], b=forms[3*i+l], c=forms[3*k+j], d=forms[3*k+l];
                pass &= allowed[a][b][c][d];
                matching &= (a|d)==(b|c);
            }
        locally_survived += pass;
        support_survived += matching;
        Rows rows=equations(forms);
        reduce(rows);
        bool rejected=false;
        for(const auto& row:rows) rejected|=obstruction(row,forms);
        if(rejected){++counts[1];continue;}
        for(const auto& p:rows) for(const auto& q:rows) for(int i=0;i<9;++i)
            if(p[i] && q[i]) rejected|=obstruction(cancel(i,p,q),forms);
        if(rejected){++counts[2];continue;}
        if(counts[3]<20){
            std::cout << "survivor " << a << ',' << b << ',' << c << ',' << d << " rank=" << rows.size() << ": ";
            for(auto t:forms) std::cout << t << ' ';
            std::cout << '\n';
        }
        ++counts[3];
    }
    std::cout << "All rectangles passed: " << locally_survived << "; all opposite supports match: " << support_survived << '\n';
    std::cout << "possible, one row, two rows, survived: ";
    for(int count:counts) std::cout << count << ' ';
    std::cout << '\n';
}
