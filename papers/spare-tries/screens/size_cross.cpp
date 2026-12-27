// Independent check in the progression n=a+A*t. No combined CRT weights.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
struct Cell {U key,a; int next;};
U inv(U a,U p){
    // ordinary Euclidean inverse modulo a small prime square
    int64_t u=1,v=0,r=a%p,s=p;
    while(s){
        auto q=r/s;
        r-=q*s;swap(r,s);
        u-=q*v;swap(u,v);
    }
    assert(r==1);
    return u<0?u+p:u;
}
U term[7][80],B;
int L,K,shift,required;
U checks,passed;
W A,lower,upper;
vector<Cell> cells;
vector<int> head;
vector<unsigned> mods;
vector<vector<unsigned char>> allowed;
U add(U x,U y,U m){return x+y>=m?x+y-m:x+y;}
void search(U x,U y,U key){
    for(int b=x>>shift; b<=int(y>>shift);++b){
        for(int a=head[b];a>=0;a=cells[a].next){
            auto &c=cells[a];
            if(c.key<x||c.key>y)continue;
            U t=key>=c.key?key-c.key:key+B-c.key;
            W n=c.a+A*t;
            if(n<=lower||n>=upper||!(n&1))continue;
            checks++;
            int left=required;
            for(int i=int(mods.size())-1;i>=0&&left<=i+1;--i)
                left-=allowed[i][n%mods[i]];
            if(left<=0)passed++;
        }
    }
}
void visit(int i,U x,U width){
    if(i==K){
        if(width<=x)search(x-width,x,x);
        else{search(0,x,x);search(B-(width-x),B-1,x);}
        return;
    }
    assert(i<7);
    for(int j=0;j<L;j++)visit(i+1,add(x,term[i][j],B),width);
}
void check(vector<int> ps,int hi){
    lower=W(1)<<L;upper=W(1)<<hi;
    K=ps.size();assert(K==6||K==7);
    A=2;B=1;
    // First three primes on the left, odd parity included.
    for(int i=0;i<K;++i){
        int m=ps[i]*ps[i];
        if(i<3)A*=m;else B*=m;
    }
    assert(B<(U(1)<<63)&&A*B>upper);
    for(int i=0;i<K;++i){
        U m=ps[i]*ps[i],base=i<3?A:B;
        U w=base/m*inv(base/m,m);
        if(i>=3)w=W(w)*inv(A%m,m)%B;
        for(int j=0;j<L;++j){
            w=add(w,w,base);term[i][j]=w;
        }
    }
    shift=0;while((B>>shift)>=(1<<19))++shift;
    head.assign(1<<19,-1);cells.clear();
    U invA=0;
    for(int t=3;t<K;t++){
        U m=ps[t]*ps[t],coef=B/m*inv(B/m,m);
        invA=add(invA,W(coef)*inv(A%m,m)%B,B);
    }
    assert(invA*A%B==1);
    for(int i=0;i<L;i++)for(int j=0;j<L;j++)for(int k=0;k<L;k++){
        U a=add(add(term[0][i],term[1][j],A),term[2][k],A);
        a=add(a,A/2,A);
        assert(a%2);
        U y=W(invA)*a%B;
        int b=y>>shift;
        cells.push_back({y,a,head[b]});head[b]=cells.size()-1;
    }
    mods.clear();allowed.clear();checks=passed=0;
    for(unsigned p=101;p<=229;p++){
        bool ok=true;for(unsigned j=2;j*j<=p;j++)if(p%j==0)ok=false;
        if(!ok||find(ps.begin(),ps.end(),int(p))!=ps.end())continue;
        mods.push_back(p*p);allowed.emplace_back(p*p,0);
        unsigned v=1;
        for(int j=0;j<L;++j){v=v*2%(p*p);allowed.back()[v]=1;}
    }
    required=L-35-(L-1)/6-(L-1)/20-(L-1)/21-K;
    visit(3,0,(upper-1)/A);
    U probes=1;for(int i=3;i<K;++i)probes*=L;
    cout<<L<<" "<<hi;for(int p:ps)cout<<" "<<p;
    cout<<" : "<<cells.size()<<" "<<probes<<" "<<checks<<" "<<passed<<endl;
}
int main(){
    string s;while(getline(cin,s)){
        istringstream line(s);int h,p;assert(line>>L>>h);
        vector<int> ps;while(line>>p)ps.push_back(p);
        check(ps,h);
    }
}
