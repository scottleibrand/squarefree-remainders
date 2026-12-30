#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using U=__uint128_t;
using L=long long;
constexpr int m=192, N=512, base=8192;
int logs[2*base+1];
struct Harmonic {L a,b,w;};
int bound(L f,bool upper){
 U y=U(abs(f))*abs(f)+m*m;
 int exponent=(y>>64)?127-__builtin_clzll(y>>64):63-__builtin_clzll(y);
 int shift=exponent-13;
 int index=y>>shift;
 // floor(log of numerator) minus ceil(log of denominator) or vice versa
 return N*(shift-2)+logs[index+upper]-logs[m*m/4]+(upper?1:-1);
}
int main(){
 for(int i=base;i<=2*base;i++)cin>>logs[i];
 vector<Harmonic> terms;
 L a,b,w;
 while(cin>>a>>b>>w){
  assert(abs(a)<=28 && abs(b)<=14 && abs(w)<=2000000000LL);
  terms.push_back({a,b,w});
 }
 assert(terms.size()==448);
 vector<L> g{0};
 while(g.back()<(L(m)<<45)){
  L step=1;
  while(m*step*2<=g.back())step*=2;
  g.push_back(g.back()+step);
 }
 assert(g.size()==46*m+1 && g.back()==(L(m)<<45));
 vector<U> area(256*N+1);
 for(int r=1;r<g.size();++r)for(int s=1;s<g.size();++s){
  L score=0;
  for(auto [a,b,w]:terms){
   L first=a*g[r-1]+b*g[s-1],last=a*g[r]+b*g[s];
   L lo=first,hi=last;
   if(a<0){lo=a*g[r]+b*g[s-1];hi=a*g[r-1]+b*g[s];}
   L near=lo<=0 && hi>=0 ? 0:min(abs(lo),abs(hi));
   L f=w<0?near:max(abs(lo),abs(hi));
   score+=w*bound(f,w>0);
  }
  L k=max(0LL,-score)/1000000000;
  assert(k<=256*N);
  area[k]+=U(g[r]-g[r-1])*(g[s]-g[s-1]);
 }
 for(int k=0;k<area.size();++k)if(area[k])
  cout<<k<<" "<<(unsigned long long)(area[k]>>64)<<" "<<(unsigned long long)area[k]<<"\n";
}
