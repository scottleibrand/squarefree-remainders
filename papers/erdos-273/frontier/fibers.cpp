// Independent replay. Read: case, sharp target, six phases per line.
// Code each orbit by distances to previously selected labelled addresses.
// Probe all ties to bound the six gap counts at equality.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;
using Six=array<int,6>;
using Vecs=set<Six>;
constexpr int N=720;
bool admiss(int d){
 if(d<4)return false;
 for(int k=2;k*k<=d+1;k++)if((d+1)%k==0)return false;
 return true;
}
struct Problem{
 int id,target,r,c;
 int bias=0, bonus=1;
 int wt(int x)const{return bias?bias+bonus*int(x%6==5):1;}
 int sumwt(const V& v)const{int n=0;for(int x:v)n+=wt(x);return n;}
 bool special,ties;
 V base,row,col,dot;
 int phase[N+1]={}, width[N]={};
 long long visited=0,probes=0,leaves=0;
 Vecs result;
 bool ok(int m,int a)const{
   if(!special)return true;
   if(m==40&&a%8==2)return false;
   return !(a%2&&(m==22||m==28||m==30||m==40||m==42||m==60));
 }
 bool graph()const{
   for(int m:base)for(int n:base)if(m<n&&n<=18){
     bool meet=(phase[m]-phase[n])%gcd(m,n)==0;
     if(meet!=((m==4&&n==10)||(m==10&&n==16)))return false;
   }
   return true;
 }
 // Equality of these signatures allows a rooted-tree isometry fixing all
 // named addresses. For the special 40 restriction, phase[16] is fixed.
 array<int,14> signature(int i,int a){
   array<int,14> s{};s[0]=a%2;
   for(int j=0;j<i;j++){
     int m=base[j],diff=abs(phase[m]-a);
     if(diff%2==0)s[j+1]=gcd(diff,gcd(m,base[i]));
   }
   return s;
 }
 bool closed(int score)const{return ties?score>target:score>=target;}
 // Distinct projections having identical intersections need only be counted once.
 struct Options{int d,cap;vector<V> addr;};
 Options project(const V& free,int d){
   vector<V> v(d);
   for(int x:free)if(ok(r*d,x%d))v[x%d].push_back(x);
   v.erase(remove_if(v.begin(),v.end(),[](auto &a){return a.empty();}),v.end());
   sort(v.begin(),v.end(),[](auto&a,auto&b){return a.size()>b.size();});
   if(v.empty())v.emplace_back();
   if(bias)sort(v.begin(),v.end(),[&](auto &a,auto &b){return sumwt(a)>sumwt(b);});
   return {d,sumwt(v[0]),move(v)};
 }
 int maximum(const V& free,int d,int p,bool weighted=false){
   assert(d>0&&d<=N);int a[N];fill_n(a,d,0);
   for(int x:free)a[x%d]+=wt(x)*(weighted?max(width[x],0):1);
   if(!special)return *max_element(a,a+d);
   int ans=0;
   for(int j=0;j<d;++j)if(ok(d*p,j))ans=max(ans,a[j]);
   return ans;
 }
 void profiles(const V& free){
   Six g{};
   for(int x:free)g[x%6]+=c*max(width[x],0);
   Vecs possible{g};
   for(int mult:{c,77})for(int d:(mult==c?col:dot)){
     vector<Six> bins(d,Six{});
     for(int x:free)bins[x%d][x%6]+=mult==c?max(width[x],0):1;
     int best=maximum(free,d,mult,mult==c);
     Vecs choices,next;
     for(int a=0;a<d;a++)if(ok(mult*d,a)&&accumulate(bins[a].begin(),bins[a].end(),0)==best)choices.insert(bins[a]);
     for(auto v:possible)for(auto u:choices){
       Six w;
       for(int i=0;i<6;i++)w[i]=v[i]-u[i];
       if(*min_element(w.begin(),w.end())>=0)next.insert(w);
     }
     possible.swap(next);
   }
   for(auto x:possible){
     assert(accumulate(x.begin(),x.end(),0)==target);
     result.insert(x);
   }
 }
 void split(const V& free,const vector<Options>& opts,int ix,int value){
   ++probes;
   int remaining=value;
   for(int d:col)remaining-=maximum(free,d,c,true);
   if(closed(remaining))return;
   if(ix==int(opts.size())){
     if(remaining<target){cerr<<"failed "<<id<<" at "<<remaining<<"\n";exit(2);}
     ++leaves;profiles(free);return;
   }
   const auto &o=opts[ix];
   for(auto &v:o.addr){
     int loss=c*(o.cap-sumwt(v));
     if(closed(remaining+loss))break;
     for(int x:v)if(--width[x]<0)loss+=c*wt(x);
     if(!closed(remaining+loss))split(free,opts,ix+1,value+loss);
     for(int x:v)++width[x];
   }
 }
 void walk(int ix,const V& free){
   if(ix==6&&id==-2&&graph())return;
   ++visited;
   int value=77*sumwt(free);
   for(int d:dot)value-=maximum(free,d,77);
   for(int d:row)value-=c*maximum(free,d,r);
   int bound=value;
   for(int d:col)bound-=r*maximum(free,d,c);
   for(int j=ix;j<int(base.size());j++)bound-=77*maximum(free,base[j],1);
   if(closed(bound))return;
   if(ix==int(base.size())){
     vector<Options> opts;
     for(int d:row)opts.push_back(project(free,d));
     for(int x:free)width[x]=r;
     split(free,opts,0,value);return;
   }
   int m=base[ix],cut=maximum(free,m,1);
   int freq[N]={};for(int x:free)freq[x%m]+=wt(x);
   set<array<int,14>> seen;
   for(int a=0;a<m;a++)if(ok(m,a)&&!closed(bound+77*(cut-freq[a]))&&seen.insert(signature(ix,a)).second){
      phase[m]=a;V next;next.reserve(free.size());
      for(int x:free)if(x%m!=a)next.push_back(x);
      walk(ix+1,next);
   }
 }
 void run(Six preset){
   special=id==0||id==6||id==35;
   for(int d=1;d<=N;++d)if(N%d==0){
     if(admiss(d))base.push_back(d);
     if(admiss(d*r))row.push_back(d);
     if(admiss(d*c))col.push_back(d);
     if(admiss(d*77))dot.push_back(d);
   }
   assert(base.size()==13&&row.size()+col.size()==22&&dot.size()==8);
   if(special)base={4,6,10,12,16,18,36,72,30,40,60,180,240};
   int start=id<0?1:special?8:6;
   for(int i=0;i<start;i++)phase[base[i]]=i<6?preset[i]:i==6?11:id;
   V free;
   for(int x=0;x<N;x++){
     bool good=true;
     for(int i=0;i<start;i++)if(x%base[i]==phase[base[i]])good=false;
     if(good)free.push_back(x);
   }
   walk(start,free);
   cout<<"bound "<<id<<" "<<target<<" orientation "<<r<<" nodes "<<visited<<" "<<probes<<" ties "<<leaves<<" vectors "<<result.size()<<endl;
   for(auto v:result){cout<<"profile "<<id;for(int n:v)cout<<" "<<n;cout<<'\n';}
 }
};
#ifndef GRID_LIBRARY
int main(int argc,char**argv){
 assert(argc>=2);
 for(;;){
    Problem t{};Six a{};
    if(!(cin>>t.id>>t.target))break;
    for(int &v:a)cin>>v;
    assert(cin);
    t.r=stoi(argv[1]);assert(t.r==7||t.r==11);t.c=77/t.r;
    t.ties=argc==3;
    if(argc>=4){
      assert(t.id==427); t.bias=stoi(argv[2]);assert(t.bias>=1&&t.bias<1000);
      t.bonus=argc==5?stoi(argv[4]):1;assert(t.bonus>0&&t.bonus<1000);
      t.target=t.target*t.bias+stoi(argv[3]);
    }
    t.run(a);
 }
}
#endif
