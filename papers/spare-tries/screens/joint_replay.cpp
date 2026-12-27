// Independent CRT sum mod the full product, followed by direct coverage checks.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
constexpr W one=1;
int L,H,T,k,s,omit,shift;
W D,low,high,weight[8][80],phase;
vector<int> small,selected;
vector<W> hits[100],keys;
vector<unsigned> pos;
U checked,phases;
W plusmod(W a,W b){W r=a+b;return r>=D?r-D:r;}
W coefficient(unsigned m){
    W p=D/m;
    for(unsigned j=1;j<m;++j)if((j*p)%m==1)return p*j;
    abort();
}
void check(W n){
    assert(n%2==1 && low<n && n<high);
    ++checked;
    // At most s other primes can be completely inactive.
    int missed=0;
    W used=0;
    for(int p:small){
        W h=hits[p][n%(p*p)];
        if(!h && ++missed>s)return;
        used|=h;
    }
    int total=__builtin_popcountll(U(used))+__builtin_popcountll(U(used>>64));
    assert(total<T);
}
void visit(W x,W a,W b){
    if(a>=b)return;
    unsigned last=pos[((b-1)>>shift)+1];
    for(unsigned i=pos[a>>shift];i<last;i++)
        if(a<=keys[i] && keys[i]<b)check(plusmod(x,keys[i]));
}
template<class F> void generate(int j,W x,W mask,F &store){
    if(j==k){store(x);return;}
    assert(j<7);
    for(int t=1;t<=L;++t)if(!(mask&(one<<t)))generate(j+1,plusmod(x,weight[j][t]),mask|(one<<t),store);
}
void run(){
    small.clear();selected.clear();
    for(int p=3;p<=97;p+=2){
        bool prime=true;
        for(int q=3;q*q<=p;++q)if(p%q==0)prime=false;
        if(!prime)continue;
        small.push_back(p);
        hits[p].assign(p*p,0);
        for(int t=1;t<=L;++t)hits[p][(one<<t)%(p*p)]|=one<<t;
    }
    for(int j=0;j<k+s;++j)if(j!=omit)selected.push_back(small[small.size()-1-j]);
    assert(int(selected.size())==k);
    low=one<<L;high=one<<H;
    D=22050;
    for(int p:selected)D*=p*p;
    assert(D>high && D<(one<<110));
    phase=coefficient(22050);
    for(int i=0;i<k;++i){
        int m=selected[i]*selected[i];
        W c=coefficient(m);
        for(int t=1;t<=L;++t)weight[i][t]=c*((one<<t)%m)%D;
    }
    shift=0;
    while((D>>shift)>=(one<<(k==6?19:25)))++shift;
    pos.assign((D>>shift)+2,0);
    auto add=[&](W w){++pos[1+(w>>shift)];};
    generate(3,0,0,add);
    partial_sum(pos.begin(),pos.end(),pos.begin());
    keys.resize(pos.back());
    auto next=pos;
    auto save=[&](W w){keys[next[w>>shift]++]=w;};
    generate(3,0,0,save);
    checked=phases=0;
    for(unsigned a=1;a<22050;a+=2){
        W mask=hits[3][a%9]|hits[5][a%25]|hits[7][a%49];
        int count=__builtin_popcountll(U(mask))+__builtin_popcountll(U(mask>>64));
        if(count+21-T!=s)continue;
        ++phases;
        W y=phase*a%D;
        for(int i=1;i<=L;++i)if(!(mask&(one<<i)))
        for(int j=1;j<=L;++j)if(i!=j&&!(mask&(one<<j)))
        for(int t=1;t<=L;++t)if(i!=t&&j!=t&&!(mask&(one<<t))){
            W x=plusmod(plusmod(y,weight[0][i]),plusmod(weight[1][j],weight[2][t]));
            W u=(low+D-x)%D,v=u+high-low;
            visit(x,u,min(D,v));
            if(v>D)visit(x,0,v-D);
        }
    }
    cout<<L<<" "<<H<<" "<<T<<" "<<k<<" "<<s<<" "<<omit<<" "<<phases<<" "<<checked<<endl;
}
int main(){
    while(cin>>L>>H>>T>>k>>s>>omit)run();
    assert(cin.eof());
}
