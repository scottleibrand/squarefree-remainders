// Exact first-representative search. Allow all placements, even overlapping ones.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using W=__uint128_t;
using U=uint64_t;
static W addmod(W x,W y,W d){return x+y>=d ? x+y-d : x+y;}
static bool prime(int p){
    for(int a=2;a*a<=p;++a)if(p%a==0)return false;
    return p>1;
}
struct Entry{W v; int next;};
struct Sieve{
    vector<Entry> table;
    vector<int> head;
    W base[7][80],D,lo,hi;
    int L,shift;
    vector<int> screen;
    vector<vector<uint8_t>> can;
    U trials=0,probed=0,pass=0;
    int need;
    void check(W x){
        if(x<lo||x>=hi)return;
        trials++;
        int left=int(screen.size()),got=0;
        for(unsigned i=0;i<screen.size();++i){
            got+=can[i][x%screen[i]];
            if(got+ --left<need)return;
        }
        pass++;
        W n=2*x+1;
        cout<<"candidate "<<U(n>>64)<<" "<<U(n)<<" "<<L<<endl;
    }
    void interval(W v,W a,W b){
        // Test a <= left < b. The complete sum must be in [lo,hi).
        if(a>=b)return;
        const int last=(b-1)>>shift;
        for(int i=a>>shift;i<=last;i++)
            for(int j=head[i];j>=0;j=table[j].next){
                W w=table[j].v;
                if(a<=w&&w<b)check(addmod(w,v,D));
            }
    }
    void test(W v){
        probed++;
        W a=lo>=v?lo-v:D-v+lo;
        W b=a+hi-lo;
        interval(v,a,min(b,D));
        if(b>D)interval(v,0,b-D);
    }
    template<int K> void right(int i,W x){
        if(i==K){test(x);return;}
        for(int j=0;j<L;j++)right<K>(i+1,addmod(x,base[i][j],D));
    }
    void run(int l,int h,vector<int> ps){
        L=l;
        lo=W(1)<<(L-1);hi=W(1)<<(h-1);
        assert(64<=l&&l<h&&h<=80&&is_sorted(ps.begin(),ps.end()));
        assert(ps.size()==6||ps.size()==7);
        D=1;
        for(int p:ps){
            assert(101<=p&&p<=229&&prime(p)&&D%p);
            D*=p*p;
        }
        assert(hi<=D&&D<(W(1)<<112));
        // x=(n-1)/2. x mod p^2 = (2^e-1)/2 mod p^2.
        auto phase=[](W pow2,int m){return int(((pow2-1)%m)*((m+1)/2)%m);};
        for(unsigned i=0;i<ps.size();++i){
            int m=ps[i]*ps[i];
            W g=D/m;
            int inv=1;while((g*inv)%m!=1)++inv;
            assert(inv<m);
            for(int e=1;e<=L;e++)base[i][e-1]=g*(U(phase(W(1)<<e,m))*inv%m);
        }
        // A necessary condition, even granting all earlier prime squares.
        need=L-11-24-(L-1)/6-(L-1)/20-(L-1)/21-int(ps.size());
        for(int p=229;p>=101;p--)if(prime(p)&&!binary_search(ps.begin(),ps.end(),p)){
            int m=p*p;
            screen.push_back(m);
            can.emplace_back(m,0);
            for(int e=1;e<=L;e++){
                int a=phase(W(1)<<e,m);
                assert(!can.back()[a]);can.back()[a]=1;
            }
        }
        assert(screen.size()+ps.size()==25);
        shift=0;while((D>>shift)>=(1<<19))shift++;
        head.assign(1<<19,-1);
        table.reserve(L*L*L);
        for(int i=0;i<L;i++)for(int j=0;j<L;j++)for(int k=0;k<L;k++){
            W v=addmod(addmod(base[0][i],base[1][j],D),base[2][k],D);
            int a=v>>shift;
            table.push_back({v,head[a]});
            head[a]=int(table.size())-1;
        }
        if(ps.size()==6)right<6>(3,0);else right<7>(3,0);
        cout<<l<<" "<<h;
        for(int p:ps)cout<<" "<<p;
        cout<<" : "<<table.size()<<" "<<probed<<" "<<trials<<" "<<pass<<endl;
    }
};
int main(){
    string s;
    while(getline(cin,s)){
        istringstream in(s);int l,h,x;
        assert(in>>l>>h);
        vector<int> p;while(in>>x)p.push_back(x);
        Sieve().run(l,h,p);
    }
}
