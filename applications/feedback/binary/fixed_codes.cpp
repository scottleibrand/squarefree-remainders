// Are separate phase-independent encoders smaller than Applied's shared code?
// g++ -O3 -std=c++20 fixed_codes.cpp -o fixed_codes && ./fixed_codes path/to/masks
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <vector>

using u = std::uint32_t;
using Sets = std::vector<int>;
constexpr int N=12, M=11025, Q=1<<N, F=Q-1;
static u masks[M][N][N];
static std::int8_t memo[Q][Q];
static Sets allowed[2];
static int dp[2][Q];
static void check(bool b) { if(!b) throw std::runtime_error("failed check"); }

static bool ok(int a,int b) {
    auto& ans=memo[a][b];
    if(ans) return ans>0;
    for(int c=0;c<M;c++){
        u v=0x7fffffff;
        for(int x=a;x;x&=x-1) for(int y=b;y;y&=y-1)
            v&=masks[c][std::countr_zero(u(x))][std::countr_zero(u(y))];
        if(!v){ ans=-1; return false; }
    }
    ans=1;
    return true;
}

// A block must work against every singleton on the opposite side.
// Partition DP takes one of these blocks containing the first unused bit.
static void compute(int side) {
    for(int a=1;a<=F;a++){
        bool valid=true;
        for(int i=0;i<N;i++) if(!(side ? ok(1<<i,a) : ok(a,1<<i))){
            valid=false; break;
        }
        if(valid) allowed[side].push_back(a);
        dp[side][a]=N+1;
        for(int b:allowed[side]) if((b&(a&-a)) && (a&b)==b)
            dp[side][a]=std::min(dp[side][a],dp[side][a^b]+1);
    }
    std::printf("side %d eligible %zu minimum %d\n",side,allowed[side].size(),dp[side][F]);
    check(dp[side][F]==4);
}

static Sets active;
static int count=0;

// At a full first partition try all eligible second partitions with <=4 blocks.
static bool solve(int side,int rem,int left) {
    if(!rem){
        if(side) return true;
        count++;
        return solve(1,F,4);
    }
    if(left<dp[side][rem]) return false;
    for(int b:allowed[side]) if((b&(rem&-rem)) && (b&rem)==b){
        if(side){
            bool fits=true;
            for(int a:active) if(!ok(a,b)){ fits=false; break; }
            if(!fits) continue;
        } else active.push_back(b);
        if(solve(side,rem^b,left-1)) return true;
        if(!side) active.pop_back();
    }
    return false;
}

static void witness(const Sets& a,const Sets& b) {
    for(const auto& part:{a,b}){
        int used=0;
        for(int x:part){ check(x && !(used&x)); used|=x; }
        check(used==F);
    }
    for(int x:a) for(int y:b) check(ok(x,y));
    std::printf("verified %zu by %zu\n",a.size(),b.size());
}

int main(int argc,char** argv) {
    static_assert(std::endian::native==std::endian::little);
    check(argc==2);
    FILE* f=std::fopen(argv[1],"rb");
    check(f && std::fread(masks,sizeof(masks),1,f)==1 && std::fgetc(f)==EOF);
    check(std::fclose(f)==0);
    compute(0); compute(1);
    check(!solve(0,F,4));
    std::printf("no four by four, enumerated %d first partitions\n",count);
    witness({1,290,28,3776},{1,2,20,744,3328});
    witness({1,2,12,240,3840},{129,322,44,3600});
}
