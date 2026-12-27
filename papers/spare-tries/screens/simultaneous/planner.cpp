// Greedy covering of 9-subsets of 25 primes by tested 6-subsets.
// No choices in this planner are trusted. A separate checker covers the 2^25 masks.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <numeric>
#include <queue>
#include <set>
#include <tuple>
using namespace std;
constexpr int width=25, N=1<<width, K=6, R=9;
using U=unsigned;
template<class Fn> void subsets(U bits, int k, U a,Fn &visit){
    if(k==0){visit(a);return;}
    while(bits){
        U x=bits&-bits;bits-=x;
        subsets(bits,k-1,a|x,visit);
    }
}
template<class Fn> void iterate(U bits,int k,Fn call){
    subsets(bits,k,0,call);
}
int main(){
    vector<int> primes;
    for(int p=101;p<=229;p+=2){
        bool ok=true;
        for(int i=2;i*i<=p;++i)if(p%i==0)ok=false;
        if(ok)primes.push_back(p);
    }
    assert(primes.size()==25);
    // All 6-sets cover C(19,3) 9-sets initially.
    vector<unsigned short> gain(N);
    vector<bool> covered(N);
    priority_queue<tuple<int,double,U>> candidates;
    iterate(N-1,K,[&](U mask){
        gain[mask]=969;
        double w=0;
        for(int i=0;i<25;i++)if(mask>>i&1)w+=log(primes[i]);
        candidates.push({969,w,mask});
    });
    int left=2042975,output=0;
    while(left>0){
        assert(!candidates.empty());
        auto [d,w,key]=candidates.top(); U m=key;candidates.pop();
        if(gain[m]!=d){if(gain[m]>0)candidates.push({gain[m],w,m});continue;}
        assert(d);
        cout<<"64 66";
        for(int i=0;i<25;i++)if(m>>i&1)cout<<" "<<primes[i];
        cout<<"\n";
        ++output;
        int before=left;
        iterate((N-1)^m,R-K,[&](U t){
            U a=t|m;
            if(covered[a])return;
            covered[a]=true;
            --left;
            iterate(a,K,[&](U j){assert(gain[j]>0);--gain[j];});
        });
        assert(before-left==d);
    }
    cerr<<"first band checks "<<output<<"\n";
}
