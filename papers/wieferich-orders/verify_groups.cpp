// Recompute all gap arrays. The certificate supplies only the choice of groups.
#ifdef NDEBUG
#error Enable assertions for verification
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using I=long long;
using Slots=vector<pair<I,int>>;
using Key=array<int,5>; // b, profile, 0=unrestricted/1=73/t=restricted order, r, h
struct Proof{I g;vector<pair<int,vector<int>>> packs;};
map<Key,Proof> cert;
constexpr I S=1000000000000LL;
constexpr int N=1660;
int tests=0, used=0;

void check(Key key,I g,I slack,const Slots& slots){
    auto [b,profile,mode,r,h]=key;
    assert(cert.count(key)&&cert.at(key).g==g);
    auto proof=cert.at(key);cert.erase(key);++tests;
    if(proof.packs.empty()&&mode<=1){
        // One ordinary row with projected period 28 and 112 large singletons.
        assert(r==113&&h==112&&b==64&&g>0);
        int x=1,k=0;
        do{x=2*x%r;++k;}while(x!=1);
        assert(k==28&&S/g/k*k<2*b);
        return;
    }
    I z=slots.at(h).first;
    map<int,int> remaining;map<int,I> value;
    for(int i=0;i<h;i++){
        auto [w,t]=slots[i];
        if(w>z){remaining[t]++;value[t]=w;}
    }
    int copies=0;
    for(auto& [n,T]:proof.packs){
        copies+=n;used+=n;assert(copies<r);
        I missing=S,full=-g;
        set<int> seen;
        for(int t:T){
            assert(t>0&&t%r&&remaining[t]>=n&&seen.count(t)==0);
            remaining[t]-=n;
            missing=min(missing,value[t]-z);
            full+=value[t];
            for(int v:seen)full-=(S-1)/lcm(t,v)+1;
            seen.insert(t);
        }
        I loss=min(full,missing);
        assert(loss>0);
        slack-=loss*n;
    }
    assert(slack<0);
}

int main(int argc,char**argv){
    assert(argc==2);
    ifstream file(argv[1]);
    Key key;
    while(file>>key[0]){
        Proof p;int count;
        assert(file>>key[1]>>key[2]>>key[3]>>key[4]>>p.g>>count);
        assert(0<=count&&count<=N);
        while(count--){
            int n,k;assert(file>>n>>k);
            assert(0<n&&n<N&&2<=k&&k<20);
            vector<int> T(k);for(int& t:T)assert(file>>t);
            p.packs.emplace_back(n,T);
        }
        assert(cert.emplace(key,p).second);
    }
    assert(file.eof());
    set<pair<int,int>> done;
    int bound,b;
    I scale,start;
    while(cin>>bound>>b>>scale>>start){
        assert(bound==N&&scale==S&&(b==52||b==64));
        int profile=(start*420+S-1)/S;
        assert(profile==310||profile==317||profile==320||profile==326);
        assert(done.emplace(b,profile).second);
        int lim=b==52?1524:1605,top=b==52?1532:1615;
        vector<I>a(N+1,start),next(N+1),opt(N);
        I z;for(int i=1;i<=N;i++){assert(cin>>z);a[i]=max(0LL,a[i-1]-z);}
        assert(a[top]>0);
        int r,F;
        while(cin>>r&&r){
            assert(cin>>F);
            vector<I>fixed(F);
            for(I& v:fixed)assert(cin>>v);
            for(I& v:opt)assert(cin>>v);
            int t,c;Slots slots;
            while(cin>>t&&t){
                assert(cin>>c);assert(t>0&&t*r<=10000&&c>0);
                I w;assert(cin>>w);
                assert(w>0&&w<=S/(t*r)+1);
                for(int i=0;i<c;++i)slots.emplace_back(w*r,t);
            }
            for(int i=0;i<=N;i++)slots.emplace_back(r*((S-1)/10001+1),0);
            sort(slots.rbegin(),slots.rend());
            for(int i=0;i<N;i++)assert(slots[i].first==opt[i]*r);
            fill(next.begin(),next.end(),S);
            for(int i=0;i<=top;i++){
                I g=a[i],left=g*r;
                for(I v:fixed)left-=min(g,v*r);
                I raw=left;
                for(int h=0;i+h<=top;h++){
                    if(h){left-=min(g,r*opt[h-1]);raw-=r*opt[h-1];}
                    next[i+h]=min(next[i+h],max(0LL,left/r));
                    int mode=(i+h==lim)?0:(r==73&&i+h==top-1)?1:(r==73&&i+h==top)?2:-1;
                    if(mode<0||left>0||h+F<r)continue;
                    bool pass=true;
                    for(int m=2;m<=10;m++){
                        __int128_t lhs=__int128_t(g)*12*b*(m*(r-F)-h); I cube=m*m*m-m;
                        if(lhs>r*S*cube)pass=false;
                        if(17<=r&&r<=97&&lhs+3*g*(r+1)*m*(m-1)>(r+1)*S*cube)pass=false;
                    }
                    if(!pass)continue;
                    assert(F<=1&&r>13);
                    if(mode<2){check({b,profile,mode,r,h},g,-raw,slots);continue;}
                    if(cert.count({b,profile,2,r,h})){
                        check({b,profile,2,r,h},g,-raw,slots);continue;
                    }
                    assert(r==73&&profile==310);
                    for(int k=0;k<(b==52?9:10);k++){
                        int idx=19+2*k;
                        int limit=(b==52?array<int,10>{11,5,10,8,9,13,15,8,11,0}
                                         :array<int,10>{9,5,9,9,8,11,12,9,9,5})[k];
                        Slots part;I slack=g-r*g;
                        for(auto p:slots){
                            if(p.second==idx&&--limit<=0)continue;
                            if(int(part.size())<h)slack+=p.first;
                            part.push_back(p);
                            if(int(part.size())>h)break;
                        }
                        check({b,profile,idx,r,h},g,slack,part);
                    }
                }
            }
            a.swap(next);
            if(r>top+3)assert(F<=1);
        }
        assert(cin);
        cout<<b<<" "<<profile<<" excluded through "<<lim<<" top 73 through "<<top-1<<endl;
    }
    assert(done.size()==8&&cert.empty()&&cin.eof());
    cout<<"Verified "<<tests<<" branches, "<<used<<" disjoint groups"<<endl;
}
