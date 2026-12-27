// Input is the little-endian success-intersection file from Applied's replay.py.
// Row mask A and second masks B[0], B[1] send 1 on labels in that mask.
// The last label always sends zero, by renaming the two branches independently.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <vector>

using u = std::uint32_t;
constexpr int L = 12, M = 11025, Q = 1<<L, F = Q-1;
constexpr u FULL = 0x7fffffff;
using Set = std::array<u,L>;
using Matrix = std::array<Set,L>;
static Matrix m[M];
static Set rows[Q], cols[Q];
static void check(bool b) { if(!b) throw std::runtime_error("verification failed"); }
static u cap(int rank) { return (1u<<(rank-2))-1; }
static int first(u v) { check(v != 0); return std::countr_zero(v)+3; }
static bool divides(const Set& a, int b, u lim) {
    u left = lim, right = lim;
    for(int j=0;j<L;j++) ((b>>j&1) ? right : left) &= a[j];
    return left && right;
}

// Decide a binary partition of columns. The default block must contain all
// labels j >= q. Try each action in its intersection. Assign the columns
// it misses to the other block, then intersect only those columns.
static int split(const Set& a, int q, u lim) {
    u common = lim;
    for(int j=q;j<L;j++) common &= a[j];
    for(u k=common;k;k&=k-1){
        u x = k & -k, y = lim;
        int b = 0;
        for(int j=0;j<q;j++) if(!(x & a[j])) { b|=1<<j; y &= a[j]; }
        if(y) return b;
    }
    return -1;
}

struct Policy {
    int a = -1, b[2]{};
    bool valid() const { return a>=0; }
};

static Policy adaptive(const std::vector<int>& candidates, int q1, int q2, int rank) {
    for(int a:candidates){
        if(a >= 1<<q1) break;
        int lo=split(rows[F^a],q2,cap(rank));
        if(lo<0) continue;
        int hi=split(rows[a],q2,cap(rank));
        if(hi>=0) return {a,{lo,hi}};
    }
    return {};
}

static int emit(FILE* fp, int phase, const Policy& p) {
    check(p.valid());
    int maxrank=0;
    std::uint64_t bits=p.a | (std::uint64_t(p.b[0])<<11) | (std::uint64_t(p.b[1])<<22);
    for(int x:{0,1}) for(int y:{0,1}){
        u v=FULL;
        for(int i=0;i<L;i++) for(int j=0;j<L;j++)
            if(((p.a>>i)&1)==x && ((p.b[x]>>j)&1)==y) v&=m[phase][i][j];
        int rank=first(v);
        maxrank=std::max(rank,maxrank);
        bits|=std::uint64_t(rank-3)<<(33+5*(2*x+y));
    }
    for(int i=0;i<7;i++) check(std::fputc(int((bits>>(8*i))&255),fp)!=EOF);
    return maxrank;
}

int main(int argc,char**argv){
    static_assert(std::endian::native==std::endian::little);
    check(argc==4);
    FILE* input=std::fopen(argv[1],"rb");
    check(input && std::fread(m,sizeof(m),1,input)==1 && std::fgetc(input)==EOF);
    check(std::fclose(input)==0);
    FILE* file=std::fopen(argv[2],"wb");
    FILE* short_rank=std::fopen(argv[3],"wb");
    check(file && short_rank);
    int shared=0, separate=0, highest=0, highest20=0, first19=-1, first20q10=-1;
    std::array<int,12> limited{}, firstbad{};
    firstbad.fill(-1);
    std::vector<int> exceptional;
    for(int c=0;c<M;c++){
        rows[0].fill(FULL); cols[0].fill(FULL);
        // Intersection over each subset of first labels (and vice versa).
        for(int a=1;a<=F;a++){
            int i=std::countr_zero(u(a)), d=a&(a-1);
            for(int j=0;j<L;j++){
                rows[a][j]=rows[d][j]&m[c][i][j];
                cols[a][j]=cols[d][j]&m[c][j][i];
            }
        }
        std::vector<int> r,s;
        for(int a=1;a<Q/2;a++){
            bool rp=true, sp=true;
            for(int j=0;j<L;j++){
                rp &= rows[a][j] && rows[F^a][j];
                sp &= cols[a][j] && cols[F^a][j];
            }
            if(rp) r.push_back(a);
            if(sp) s.push_back(a);
        }
        // Empty binary parts can always be refined when both full alphabets are allowed.
        Policy chosen;
        for(int a:r) if(divides(rows[a],a,FULL) && divides(rows[F^a],a,FULL)){
            chosen={a,{a,a}}; shared++; break;
        }
        if(!chosen.valid()) for(int a:r){
            for(int b:s) if(divides(rows[a],b,FULL) && divides(rows[F^a],b,FULL)){
                chosen={a,{b,b}}; break;
            }
            if(chosen.valid()) break;
        }
        if(chosen.valid()) separate++;
        else { exceptional.push_back(c); chosen=adaptive(r,11,11,33); }
        highest=std::max(highest,emit(file,c,chosen));
        highest20=std::max(highest20,emit(short_rank,c,adaptive(r,11,11,20)));
        if(first19<0 && !adaptive(r,11,11,19).valid()) first19=c;
        if(first20q10<0 && !adaptive(r,10,10,20).valid()) first20q10=c;
        check(adaptive(r,10,10,21).valid());
        check(adaptive(r,9,11,33).valid());
        for(int q=1;q<=11;q++){
            if(adaptive(r,q,q,33).valid()) limited[q]++;
            else if(firstbad[q]<0) firstbad[q]=c;
        }
    }
    check(std::fclose(file)==0 && std::fclose(short_rank)==0);
    std::printf("shared %d, separate including shared %d, adaptive %d\n",shared,separate,M);
    std::printf("need first bit at second call for phases");
    for(int c:exceptional) std::printf(" %d",c);
    std::printf("\nmaximum rank when minimizing feedback %d, when capped %d\n",highest,highest20);
    std::printf("cap 19 first fails %d, ten labels cap 20 first fails %d\n",first19,first20q10);
    for(int q=1;q<=11;q++)
        std::printf("named labels %d, adaptive phases %d, first failure %d\n",q,limited[q],firstbad[q]);
    check(shared==8627 && separate==11015 && highest20==20 && first19==6662);
    check(limited[9]==11023 && firstbad[9]==1673 && limited[10]==M && first20q10==2321);
}
