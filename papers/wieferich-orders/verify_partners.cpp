// Recompute all layers and check the two partner tests.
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
#include <string>
#include <vector>
using namespace std;
using I=long long;
using Slots=vector<pair<I,int>>;
constexpr I S=1000000000000LL;
constexpr int N=1660;
using Items=vector<pair<I,int>>;
I best(Items v,int h){
    sort(v.rbegin(),v.rend());
    I sum=0;
    for(auto [w,k]:v){
        int take=min(h,k);sum+=take*w;h-=take;
        if(h==0)return sum;
    }
    abort();
}
I ceilS(I d){return 1+(S-1)/d;}
int wheel(int M,int profile){
    static map<pair<int,int>,int> cache;
    int d=gcd(M,420),ans=0;
    if(cache.count({d,profile}))return cache.at({d,profile});
    for(int a=0;a<20;a++)for(int b=0;b<21;b++){
        vector<int> v(d);
        for(int x=0;x<420;x++)if(x%6&&x%20!=a&&x%21!=b)v[x%d]++;
        if(accumulate(v.begin(),v.end(),0)==profile)
            ans=max(ans,d * *max_element(v.begin(),v.end()));
    }
    return cache[{d,profile}]=ans;
}
// In preparation mode collect *all* feasible moduli, even if one passes.
bool enough(int r,int b,int h,I g,int profile,vector<int>* feasible=nullptr){
    int need=2*(r-1)-h;
    if(need<=0||S/g>500)return true;
    int ord=1;for(int x=2;x!=1;x=2*x%r)ord++;
    for(int m=1;m*g<=S;m++){
        if(h<r&&m%ord)continue;
        int count=0;
        for(int i=1;i<=m;i++)if(m%i==0&&r*i>1228&&i%r){
            int phi=0;
            for(int j=1;j<=i;j++)phi+=gcd(i,j)==1;
            count+=((r-1)*phi+2)/(2*b);
        }
        if(count>=need && g*m*420<=S*wheel(m,profile)){
            if(!feasible)return true;
            feasible->push_back(m);
        }
    }
    return feasible && !feasible->empty();
}

// The cases reaching this stage have r=113. Reconstruct the earlier
// paid menus from their labelled layers. Bound unlisted periods twice.
void sliceCheck(int r,int h,I g,int profile,int early,int m,const Items& earlier){
    assert(r==113&&profile==310&&early>0);
    assert(m%17==0||m%23==0);
    int q=m%17==0?17:23,B=m/q;
    assert(B%q);
    map<int,int> mx;
    auto credit=[&](int d){
        int z=gcd(d,420);
        if(!mx.count(z))mx[z]=wheel(z,profile);
        I w=(mx[z]*S+420LL*d-1)/(420LL*d);
        return w+(d%q?0:ceilS(lcm(B,d)));
    };
    I supply=credit(364)+credit(1755);
    for(int p=11;p<r;++p){
        bool prime=true;
        for(int j=2;j*j<=p;j++)if(p%j==0)prime=false;
        if(!prime)continue;
        int d=1;
        for(int x=2;x!=1;x=2*x%(p*p))d++;
        supply+=credit(d);
    }
    vector<I> v(early,2*ceilS(10001));
    for(auto [d,k]:earlier)v.insert(v.end(),min(k,early),credit(d));
    sort(v.rbegin(),v.rend());
    supply+=accumulate(v.begin(),v.begin()+early,0LL);
    I demand=S*profile/420+(q-2)*g;
    assert(demand>supply);
    cout<<"slice 64 "<<r<<" "<<h<<" "<<g<<" "<<m<<" "<<q<<" "<<demand
        <<" "<<supply<<" "<<demand-supply<<endl;
}
bool exclude(int r,int h,I g,const Slots& slots,bool joint){
    map<int,pair<I,int>> rows;
    for(auto [v,t]:slots)if(t){rows[t].first=v;rows[t].second++;}
    I tail=r*ceilS(10001);
    Items priced={{tail,h}};
    for(auto [t,entry]:rows){
        auto [bound,k]=entry;
        if(t%r && bound>tail)for(int a:{0,1,2,4}){
            if(!joint && a)continue;
            Items jointItems;
            for(auto [u,e]:rows)
                jointItems.emplace_back(4*ceilS(lcm(t,u))+a*e.first,e.second);
            jointItems.emplace_back(4*ceilS(t*(1+10000/(r*t)))+a*tail,h);
            I num=max(0LL,best(jointItems,h)-a*(r-1)*g);
            bound=min(bound,(num+4*(r-1)-1)/(4*(r-1)));
        }
        priced.emplace_back(bound,k);
    }
    return best(priced,h)<(r-1)*g;
}

bool many(int r,int h,I g,const Slots& slots){
    map<int,pair<I,int>> rows;
    for(auto [v,t]:slots)if(t){rows[t].first=v;rows[t].second++;}
    I tail=r*ceilS(10001);
    for(int rep=0;rep<5;rep++){
        Items priced={{tail,h}};
        auto nxt=rows;
        for(auto [t,entry]:rows){
            auto [bound,k]=entry;
            if(t%r)for(int a:{0,1,2,4}){
                Items joint;
                for(auto [u,e]:rows)
                    joint.emplace_back(4*min(e.first,ceilS(lcm(t,u)))+a*e.first,e.second);
                joint.emplace_back(4*min(tail,ceilS(t*(1+10000/(r*t))))+a*tail,h);
                I num=max(0LL,best(joint,h)-a*(r-1)*g);
                bound=min(bound,(num+4*(r-1)-1)/(4*(r-1)));
            }
            nxt[t].first=bound;
            priced.emplace_back(bound,k);
        }
        if(best(priced,h)<(r-1)*g)return true;
        if(nxt==rows)break;
        rows.swap(nxt);
    }
    return false;
}
int main(int argc, char** argv){
    bool prep=argc==2 && string(argv[1])=="--preparation";
    bool trial=argc==2 && string(argv[1])=="--orbit";
    bool weighted=argc==2 && string(argv[1])=="--weighted";
    assert(argc==1||prep||trial||weighted);
    set<pair<int,int>> done;
    int bound,b,profile;
    I scale,start;
    while((!weighted || (cin>>profile)) && (cin>>bound>>b>>scale>>start)){
        assert(bound==N&&scale==S&&(b==52||b==64));
        if(!weighted)profile=(start*420+S-1)/S;
        assert(profile==310||profile==317||profile==320||profile==326);
        assert(done.emplace(b,profile).second);
        int top=b==52?1535:1607,hits=0,singles=0,alone=0;
        if(prep)top=b==52?1539:1609;
        if(trial)top=b==52?1550:1620;
        if(weighted)top=b==52?1600:1660;
        Items earlier;
        assert(top>0&&top<=N);
        vector<I>a(N+1,start),next(N+1),opt(N);
        I z;for(int i=1;i<=N;i++){assert(cin>>z);a[i]=max(0LL,a[i-1]-z);}
        assert(a[top]>0);
        // Orders smooth through seven are not labelled in the stream.
        // At the 113 endpoint they must be included in the paid option list.
        if(prep){
            int d,k;
            while(cin>>d&&d){
                assert(cin>>k&&k>0);
                earlier.emplace_back(d,k);
            }
        }
        int r,F;
        while(cin>>r&&r){
            assert(cin>>F);
            vector<I>fixed(F);
            for(I& v:fixed)assert(cin>>v);
            for(I& v:opt)assert(cin>>v);
            int t,c;Slots slots;Items current;
            while(cin>>t&&t){
                assert(cin>>c);assert(t>0&&t*r<=10000&&c>0);
                I w;assert(cin>>w);current.emplace_back(t*r,c);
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

                for(int h=0;i+h<=top;h++){
                    if(h){left-=min(g,r*opt[h-1]);}
                    next[i+h]=min(next[i+h],max(0LL,left/r));
                    if(i+h!=top||left>0||h+F<r)continue;
                    bool pass=true;
                    for(int m=2;!weighted&&m<=10;m++)
                        if(__int128_t(g)*12*b*(m*(r-F)-h)>r*S*(m*m*m-m))pass=false;
                    if(!pass)continue;
                    assert(r>13&&F<=1&&g>0);
                    vector<int> candidates;
                    if(!enough(r,b,h,g,profile,(prep||trial)?&candidates:nullptr)){singles++;continue;}
                    if(trial||weighted){
                        if(many(r,h,g,slots)){hits++;continue;}
                        assert(trial&&!candidates.empty());
                        cout<<"cases "<<b<<" "<<profile<<" "<<top<<" "<<r<<" "<<h<<" "<<g;
                        for(int m:candidates)cout<<" "<<m;
                        cout<<endl;
                        continue;
                    }
                    alone+=exclude(r,h,g,slots,false);
                    if(exclude(r,h,g,slots,true)){hits++;continue;}
                    assert(prep&&b==64&&!candidates.empty());
                    for(int m:candidates)sliceCheck(r,h,g,profile,i,m,earlier);
                }
            }
            a.swap(next);earlier.insert(earlier.end(),current.begin(),current.end());
        }
        assert(cin);
        cout<<b<<" "<<profile<<" "<<top<<" "<<hits<<" "<<singles<<" "<<alone<<endl;
    }
    assert(done.size()==8&&cin.eof());
}
