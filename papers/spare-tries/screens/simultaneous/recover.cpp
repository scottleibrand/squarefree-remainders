// Certify one squarefree remainder in the first 16 tries of each listed input.
// No probable-prime or squarefree library routine is used.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
int main() {
    string line;
    map<W,int> inputs;
    while(getline(cin,line)){
        if(line.find("active ")!=0)continue;
        string tag;
        int L,total;
        U hi,lo;
        istringstream in(line);
        assert(in>>tag>>L>>hi>>lo>>total);
        W n=(W(hi)<<64)+lo;
        assert(L==64 && hi>=1 && hi<4 && (lo&1));
        inputs[n]=total;
    }
    assert(inputs.size()==596);
    constexpr U B=20101;
    vector<U> ps;
    for(U p=3;p<=B;p+=2){
        bool ok=true;
        for(U r=3;r*r<=p;r+=2)if(p%r==0)ok=false;
        if(ok)ps.push_back(p);
    }
    int last=0;
    U tests=0;
    map<int,int> cases;
    for(auto item:inputs){
        W n=item.first;
        vector<pair<W,int>> options;
        for(int e=1;e<=16;e++){
            W v=n-(W(1)<<e);
            bool ok=true;
            for(U p:ps){
                if(v%p==0)v/=p;
                if(v%p==0){ok=false;break;}
            }
            if(ok)options.push_back({v,e});
        }
        sort(options.begin(),options.end());
        bool found=false;
        for(auto [v,e]:options){
            bool ok=true;
            for(U t=B+2;W(t)*t<=v;t+=2){
                ++tests;
                if(v%(W(t)*t)==0){ok=false;break;}
            }
            if(ok){
                cout<<U(n>>64)<<" "<<U(n)<<" "<<e<<"\n";
                found=true;
                ++cases[e];
                last=max(last,e);
                break;
            }
        }
        assert(found);
    }
    cerr<<"distinct inputs "<<inputs.size()<<" verified by try "<<last<<" residual tests "<<tests<<"\n";
    for(auto [e,c]:cases)cerr<<"chosen try "<<e<<" inputs "<<c<<"\n";
}
