// Scan budgets directly. Only the final layer uses the new hole constraints.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using I=long long;
using Wide=__int128_t;
constexpr I S=1000000000000LL;
constexpr int ceiling=1601;
struct Result{
    int minimum=ceiling;
    int small[4]={ceiling,ceiling,ceiling,ceiling};
    set<int> peaks;
    void visit(int b,int r,int F,int h,I g,int budget){
        // Necessary number of rows smaller than 2^B in this one layer.
        const int bits[]={b+1,b+8,b+16,2*b};
        minimum=min(minimum,budget);
        peaks.insert(r);
        for(int j=0;j<4;j++){
            int B=bits[j],need=0;
            for(int m=2;m<=20 && g;m++){
                Wide delta=Wide(12)*B*g*(m*(r-F)-h)-Wide(S)*r*(m*m*m-m);
                I unit=12*g*(B-b)*(m-1);
                if(delta>0)need=max(need,int((delta+unit-1)/unit));
            }
            assert(need<=h);
            small[j]=min(small[j],need);
        }
    }
};
int main(int argc,char** argv){
    assert(argc==1 || (argc==2 && string(argv[1])=="extended"));
    int N,b,r,F,count=0;
    I scale,start;
    while(cin>>N>>b>>scale>>start){
        assert(N==1600 && scale==S && (b==52||b==64));
        vector<I> a(N+1,start),next(N+1),opt(N);
        I x;
        for(int i=1;i<=N;i++){cin>>x;a[i]=max(0LL,a[i-1]-x);}
        assert(a[N]>0);
        int limit=(argc==1)?(b==52?1384:1438):(b==52?1518:1596);
        Result current;
        while(cin>>r&&r){
            cin>>F;
            vector<I> fixed(F);
            for(I& z:fixed)cin>>z;
            for(I& z:opt)cin>>z;
            assert(cin && r<=N+3 && is_sorted(opt.rbegin(),opt.rend()));
            fill(next.begin(),next.end(),S);
            for(int i=0;i<=limit;i++){
                const I g=a[i];
                I left=g*r;
                for(I z:fixed)left-=min(g,r*z);
                for(int h=0;i+h<=limit;++h){
                    if(h)left-=min(g,r*opt[h-1]);
                    next[i+h]=min(next[i+h],max(0LL,left/r));
                    if(left>0 || h+F<r)continue;
                    bool possible=true;
                    for(int m=2;m<=10;++m)
                        if(Wide(g)*(m*(r-F)-h)*12*b>Wide(S)*r*(m*m*m-m))possible=false;
                    if(r>=17&&r<=97)for(int m=2;m<=10;++m)
                        if(Wide(g)*((m*(r-F)-h)*12*b+3*(r+1)*m*(m-1))>Wide(S)*(r+1)*(m*m*m-m))possible=false;
                    if(possible){
                        current.visit(b,r,F,h,g,i+h);
                        cerr<<b<<" "<<r<<" "<<h<<" "<<g<<" "<<left<<" "<<fixed.at(0)<<endl;
                    }
                }
            }
            a.swap(next);
        }
        assert(cin);
        cout<<"b "<<b<<" initial "<<start<<" limit "<<limit;
        if(current.peaks.empty())cout<<" none";
        else{
            cout<<" first "<<current.minimum<<" peak";
            for(int p:current.peaks)cout<<" "<<p;
            cout<<" small";
            for(int x:current.small)cout<<" "<<x;
        }
        cout<<endl;
        assert(current.minimum>=limit);
        ++count;
    }
    assert(cin.eof()&&count==8);
}
