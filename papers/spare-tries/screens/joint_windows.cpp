// Count distinct hits of primes through 97 for a single odd n.
// Use the actual joint coverage modulo 3^2*5^2*7^2, then join two CRT lists.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
constexpr U C=2*9*25*49;
constexpr int primes[]={97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11};
constexpr W one=1;
U inv(U x,U m){
    int64_t a=1,b=0;
    U r=x%m,s=m;
    while(s){int64_t k=r/s;r%=s;swap(r,s);a-=k*b;swap(a,b);}
    assert(r==1);
    U t=a<0?a+int64_t(m):a;
    assert(t<m&&W(x)*t%m==1);return t;
}
U add(U x,U y,U m){return x+y>=m?x+y-m:x+y;}
struct Phase{U n; W mask; int hits;};
int count(W m){return __builtin_popcountll(U(m))+__builtin_popcountll(U(m>>64));}
struct Search{
    int L,H,target,K,slack,omitted,depth,shift;
    U A,B,left[3][80],right[4][80],scale,start,span;
    U tried=0,checked=0,viable=0,joins=0;
    vector<int> pick,rest;
    vector<vector<unsigned char>> pos;
    vector<U> keys;
    vector<unsigned> offset;
    vector<Phase> phases;
    void init(){
        for(U a=1;a<C;a+=2){
            W mask=0;
            for(int i=1;i<=L;++i)for(int m:{9,25,49})
                if(a%m==(one<<i)%m)mask|=one<<i;
            int h=count(mask);
            if(h+21>=target && h+21-target==slack)phases.push_back({a,mask,h});
        }
        // If at most s witnesses add no new position, some K among
        // the first K+s have distinct hits outside the phase.
        assert(slack==0 || slack==1);
        assert((!slack && omitted==-1)||(slack && 0<=omitted&&omitted<=K));
        for(int j=0;j<21;++j){
            if(j<K+slack && j!=omitted)pick.push_back(primes[j]);
            else rest.push_back(primes[j]);
        }
        assert(int(pick.size())==K);
        A=C;B=1;depth=K-3;
        for(int j=0;j<K;++j){
            U m=pick[j]*pick[j];
            if(j<3)A*=m;else B*=m;
        }
        assert(A<(one<<60)&&B<(one<<60)&&W(A)*B>(one<<H));
        scale=inv(A,B);
        auto fill=[&](U M,U m,U mul,U *out){
            U x=W(M/m*inv(M/m,m))*mul%M;
            for(int i=1;i<=L;++i){x=add(x,x,M);out[i]=x;}
        };
        for(int j=0;j<K;++j){
            U m=pick[j]*pick[j];
            if(j<3)fill(A,m,1,left[j]);
            else fill(B,m,scale,right[j-3]);
        }
        start=(one<<L)/A;
        span=((one<<H)-1)/A-start;
        assert(start+span<B);
        for(int p:rest){
            int m=p*p;
            pos.emplace_back(m,0);
            for(int i=1;i<=L;++i){
                int r=(one<<i)%m;
                assert(!pos.back()[r]);
                pos.back()[r]=i;
            }
        }
    }
    template<class T> void generate(int d,U r,W used,T &put){
        if(d==depth){put(r);return;}
        assert(d<4);
        for(int i=1;i<=L;++i)if(!(used&(one<<i)))
            generate(d+1,add(r,right[d][i],B),used|(one<<i),put);
    }
    void build(){
        shift=0;
        while((B>>shift)>=(1u<<(depth==3?19:25)))++shift;
        offset.assign(((B-1)>>shift)+2,0);
        auto first=[&](U r){++offset[1+(r>>shift)];};
        generate(0,0,0,first);
        partial_sum(offset.begin(),offset.end(),offset.begin());
        keys.resize(offset.back());
        vector<unsigned> next=offset;
        auto second=[&](U r){keys[next[r>>shift]++]=r;};
        generate(0,0,0,second);
    }
    void check(W n,W used,int need){
        if(n<=(one<<L)||n>=(one<<H))return;
        ++checked;
        // Give full credit to all K chosen primes. Missing cross-list
        // distinctness only enlarges the set of candidates.
        for(int j=0;j<int(rest.size());++j){
            int i=pos[j][n%pos[j].size()];
            if(i&&!(used&(one<<i))){used|=one<<i;--need;}
            if(need>int(rest.size())-j-1)return;
        }
        ++viable;
        cout<<"candidate "<<U(n>>64)<<" "<<U(n)<<endl;
    }
    void interval(U a,U l,U r,U base,W mask,int need){
        for(unsigned k=offset[l>>shift];k<offset[(r>>shift)+1];++k){
            U key=keys[k];
            if(key<l||key>r)continue;
            ++joins;
            U t=key>=base?key-base:key+B-base;
            check(a+W(A)*t,mask,need);
        }
    }
    void run(){
        init();
        if(phases.empty())return;
        build();
        U coef=A/C*inv(A/C,C);
        for(auto [x,mask,h]:phases){
            U c=W(x)*coef%A;
            for(int i=1;i<=L;++i)if(!(mask&(one<<i))){
                U u=add(c,left[0][i],A);
                W mi=mask|(one<<i);
                for(int j=1;j<=L;++j)if(!(mi&(one<<j))){
                    U v=add(u,left[1][j],A);
                    W mj=mi|(one<<j);
                    for(int k=1;k<=L;++k)if(!(mj&(one<<k))){
                        ++tried;
                        U a=add(v,left[2][k],A);
                        U base=W(a)*scale%B;
                        U l=add(base,start,B),r=l+span;
                        W mk=mj|(one<<k);
                        interval(a,l,min(r,B-1),base,mk,target-h-K);
                        if(r>=B)interval(a,0,r-B,base,mk,target-h-K);
                    }
                }
            }
        }
        cout<<L<<" "<<H<<" "<<target<<" "<<K<<" "<<slack<<" "<<omitted<<" "
            <<phases.size()<<" "<<tried<<" "<<keys.size()<<" "<<joins<<" "<<checked<<" "<<viable<<endl;
    }
};
int main(int argc,char **argv){
    assert(argc==7);
    Search s;
    s.L=stoi(argv[1]);s.H=stoi(argv[2]);s.target=stoi(argv[3]);s.K=stoi(argv[4]);
    s.slack=stoi(argv[5]);s.omitted=stoi(argv[6]);
    assert(1<=s.L&&s.L<s.H&&s.H<=80&&(s.K==6||s.K==7));
    s.run();
}
