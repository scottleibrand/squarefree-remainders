#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
using T=unsigned __int128;
struct Timer {
    chrono::steady_clock::time_point start=chrono::steady_clock::now();
    double seconds()const{return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
};
inline void require(bool ok,const char* s){if(!ok)throw logic_error(s);}
inline U isqrt(U n){
    U r=sqrt(double(n));while(r*r>n)--r;while((r+1)*(r+1)<=n)++r;return r;
}
inline vector<I> primes_to(U n){
    vector<I> ps;
    if(n<2)return ps;
    ps.push_back(2);
    vector<bool> bad(n/2+1);
    for(U p=3;p<=n;p+=2)if(!bad[p/2]){
        ps.push_back(p);
        if(p*p<=n)for(U j=p*p;j<=n;j+=p+p)bad[j/2]=true;
    }
    return ps;
}
struct Divisor {
    U inv=1,top;
    explicit Divisor(U q):top(UINT64_MAX/q){
        for(int j=0;j<6;j++)inv*=2-q*inv;
        require(inv*q==1,"inverse");
    }
    bool divides(U n)const{return n*inv<=top;}
};
inline bool any_small(const Divisor* a,I size,U n){
    for(I i=0;i<size;i++)if(a[i].divides(n))return true;
    return false;
}
constexpr U N=218243035014578023ULL,P=118108586701384927ULL;
constexpr I shifts7[]={1,2,4,8,32,64,128,256,512,2048};
