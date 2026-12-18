// C++20 research variant of the interval algorithm. Shared bit circuit from
// the recovered C++17 implementation, with inverse tests for small divisors.
#include "common.hpp"
#define main replay_cli
#define isqrt replay_sqrt
#include "a377587_replay.cpp"
#undef main
#undef isqrt
#ifndef BLOCK_BITS
#define BLOCK_BITS 20
#endif
constexpr I size1=1U<<BLOCK_BITS;
static_assert(16<=BLOCK_BITS&&BLOCK_BITS<=26);
constexpr U band=1ULL<<31;
template<int K> struct Bands {
    static constexpr I pad=1U<<(K-1);
    static constexpr I skip=K-(K+5)/6-4;
    U low,high,hits=0,checked=0;
    I top;
    vector<I> ps,sq,offset;
    vector<vector<I>> bins;
    vector<Divisor> tests;
    vector<U> flags;
    Bands(U a,U b):low(a),high(b),top(max(251U,I(2*cbrt(double(high))))),
      ps(primes_to(top)),bins(band/size1),flags((size1+pad)/64+lanes){
        for(I j=1;j<2+skip;j++){U p=ps.at(j);tests.emplace_back(p*p);}
        for(I j=2+skip;j<ps.size()&&ps[j]<1024;j++)sq.push_back(ps[j]*ps[j]);
        offset.resize(sq.size());
    }
    inline void check(U first,I j){
        U n=first+2*j;
        ++checked;
        for(I s=1;s<=pad;s*=2){
            I t=j+pad-s;
            if((flags[t/64]>>(t%64))&1)continue;
            if(!any_small(tests.data(),I(tests.size()),n-2*s))return;
        }
        cout<<"hit "<<n<<"\n";++hits;
    }
    void run(){
        const U count=(high-low)/2;
        for(U base=0;base<count;base+=band){
            U width=min(band,count-base);
            U first=low+2*base+1-2*pad,last=first+2*(width+pad-1);
            for(auto &r:bins)r.clear();
            auto mark=[&](U v){
                U t=(v-first)/2;
                if(t<pad)flags[t/64]|=U(1)<<(t%64);
                else bins[(t-pad)>>BLOCK_BITS].push_back(I((t-pad)&(size1-1)));
            };
            fill_n(flags.begin(),pad/64,U(0));
            for(I j=0;j<sq.size();j++){
                U q=sq[j],d=first/q+(first%q!=0);
                U v=((d|1)*q-first)/2;
                while(v<pad){flags[v/64]|=U(1)<<(v%64);v+=q;}
                offset[j]=I(v-pad);
            }
            for(I j=I(2+skip+sq.size());j<ps.size();j++){
                U p=ps[j],q=p*p;
                if(q>last)break;
                U d=(first/q+(first%q!=0))|1;
                for(U v=d*q;v<=last;v+=2*q)mark(v);
            }
            U stop=last/(U(top+1)*(top+1));
            for(U m=1;m<=stop;m+=2){
                U d=isqrt(last/m);
                if(!(d&1))--d;
                for(;d>top && m*d*d>=first;d-=2)mark(m*d*d);
            }
            for(U b=0;b<width;b+=size1){
                I len=I(min<U>(size1,width-b));
                U* body=flags.data()+pad/64;
                fill_n(body,(len+63)/64+lanes,U(0));
                for(I j=0;j<sq.size();j++){
                    I v=offset[j],q=sq[j];
                    for(;v<len;v+=q)body[v/64]|=U(1)<<(v%64);
                    offset[j]=v-len;
                }
                for(I t:bins[b>>BLOCK_BITS])body[t/64]|=U(1)<<(t%64);
                for(I t=0;t<len;t+=lanes*64){
                    V live=four_or_more<K>(body+t/64);
                    if(!::any(live))continue;
                    U a[lanes];store(a,live);
                    for(I j=0;j<lanes;j++)for(U v=a[j];v;v&=v-1){
                        I i=t+64*j+countr_zero(v);
                        if(i<len)check(first+2*(b+pad),i);
                    }
                }
                if(b+len<width)memmove(flags.data(),body+(len-pad)/64,pad/8);
            }
        }
        cout<<"range "<<low<<" "<<high<<" exponents "<<K<<" odd_checked "<<count<<" hits "<<hits<<"\n";
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 2;
    U a=stoull(argv[1]),b=stoull(argv[2]),k=stoul(argv[3]);
    if(a%2||b%2||b<=a||b>=(1ULL<<62)||k<11||k>16||a<(1ULL<<k))return 2;
#define RUN(K) case K: Bands<K>(a,b).run();break;
    switch(k){RUN(11) RUN(12) RUN(13) RUN(14) RUN(15) RUN(16)}
    return 0;
}
