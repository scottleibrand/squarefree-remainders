// Verify the subset design by upward closure on all masks of the 25 primes.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using U=uint64_t;
using W=__uint128_t;
constexpr int N=25, blocks=1<<(N-6);
const int bands[][5]={
    // first positions, upper exponent, small-prime bound, violation needs, anchor width
    {64,66,38,9,6},{66,69,38,11,6},{69,72,39,13,6},{72,75,39,16,6},
    {75,78,40,18,6},{78,83,42,19,7},{83,89,44,22,7}};
int main(){
    vector<int> ps;
    for(int p=101;p<=229;p++){
        bool pr=true;
        for(int d=2;d<p;d++)if(p%d==0)pr=false;
        if(pr)ps.push_back(p);
    }
    assert(ps.size()==N);
    vector<vector<U>> flags(7,vector<U>(blocks));
    vector<int> counts(7);
    string s;
    while(getline(cin,s)){
        istringstream in(s);
        int l,h,j=0,p;
        assert(in>>l>>h);
        while(j<7&&bands[j][0]!=l)++j;
        assert(j<7&&h==bands[j][1]);
        int len=bands[j][4],mask=0,prior=0;
        W a=2,b=1;
        for(int k=0;k<len;k++){
            assert(in>>p);
            assert(prior<p);
            prior=p;
            int i=find(ps.begin(),ps.end(),p)-ps.begin();
            assert(i<N);
            mask|=1<<i;
            (k<3?a:b)*=p*p;
        }
        assert(!(in>>s));
        assert(a<(W(1)<<62)&&b<(W(1)<<63));
        assert((W(1)<<h)<a*b && a*b<(W(1)<<113));
        assert(__builtin_popcount(unsigned(mask))==len);
        U bit=U(1)<<(mask&63);
        assert(!(flags[j][mask>>6]&bit));
        flags[j][mask>>6]|=bit;
        ++counts[j];
    }
    for(int j=0;j<7;j++){
        auto &d=flags[j];
        for(int i=0;i<6;i++){
            U m=0;
            for(int t=0;t<64;t++)if(!(t>>i&1))m|=U(1)<<t;
            for(U &v:d)v|=(v&m)<<(1<<i);
        }
        for(int r=1;r<blocks;r*=2)for(int i=0;i<blocks;i+=2*r)
            for(int k=0;k<r;k++)d[i+r+k]|=d[i+k];
        int worst=0;
        for(int i=0;i<blocks;i++){
            U z=~d[i];
            while(z){
                int k=__builtin_ctzll(z);
                z&=z-1;
                worst=max(worst,__builtin_popcount((unsigned(i)<<6)|unsigned(k)));
            }
        }
        const auto &[l,h,t,need,width]=bands[j];
        assert(need==l-17-t && worst<need);
        cout<<l<<" "<<h<<" tests "<<counts[j]<<" width "<<width
            <<" largest mask avoiding tests "<<worst<<" plus small bound "<<t
            <<" leaves "<<l-t-worst<<"\n";
    }
}
