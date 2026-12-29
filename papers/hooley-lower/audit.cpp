// Ordered cells, in integer units of 1/n. Every peak trial uses a fixed
// physical location chosen at the upper corner. Ties count repeatedly.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using I=int64_t;
using namespace std;
constexpr I U=1000000000000LL;
constexpr I N=32768;
constexpr I n0=1024;
constexpr I ratio=N/n0;
constexpr I K=1000000;
using Wide=__int128_t;
I floorDiv(Wide v,I d){assert(d>0);return v>=0?v/d:-((-v+d-1)/d);}
I ceilDiv(Wide v,I d){return -floorDiv(-v,d);}
I slope[n0]={},credit[n0]={};
template<int K> struct Points {
  array<I,1<<K> a{};
  I r;
  Points(I n,array<I,K> p):r(n){
    int m=1;
    for(I x:p){
      for(int i=0;i<m;i++)a[i+m]=a[i]+x;
      m*=2;r-=x;
    }
  }
  // twice-location y, in grid units. Sorted heights convert the double sum of minima to a linear sum.
  I score(I y)const{
    I v[1<<K],s=0; int m=0;
    for(I x:a){
      I h=r-abs(y-r-2*x);
      if(h>0){int i=m++;while(i && v[i-1]<h){v[i]=v[i-1];--i;}v[i]=h;}
    }
    for(int i=0;i<m;i++)s+=(2*i+1)*v[i];
    return 3*s;
  }
};
template<int K> I gain(I n,I b,array<I,K> p){
  Points<K> low(n,p);
  I den=1;
  for(auto& x:p)den*=++x;
  Points<K> high(n,p);
  assert(high.r>=0);
  I best=b*high.r/1000;
  // Try singleton and doubleton clusters. All terms, including all other starts, enter score.
  I v[10]; int m=0;
  for(int i=0;i<K;i++){
    v[m++]=p[i];
    if(K==4)for(int j=0;j<i;j++)v[m++]=p[i]+p[j];
  }
  for(int i=0;i<m;i++)for(int j=0;j<=i;j++){
    if(abs(v[i]-v[j])>=high.r)continue;
    I y=high.r+v[i]+v[j];
    if(y<=n)best=max(best,high.score(y));
  }
  I g=best-low.score(n);
  if(g<=0)return 0;
  credit[p[0]-1]+=floorDiv(Wide(g)*U,den);
  slope[p[0]-1]+=ceilDiv(Wide(high.r)*U,den);
  return floorDiv(Wide(g)*U,den);
}
void check(I n,I b,bool quad){
  I triple=0,four=0,extra=0;
  for(I p=n/5;p<n/2;p++)for(I q=1;q<p;q++){
    bool sw=8*p>=3*n;
    if(sw&&(p+2*q<n || 7805*n-19805*(p+1)+4195*q<0))continue;
    I rem=n-p-q;
    for(I z=(rem+1)/2;z<q && z<=rem-3;z++)
      triple+=gain<3>(n,b,{p,q,z});
    if(quad)for(I z=(rem+2)/3;z<q && 2*z+4<=rem;z++)
      for(I j=(rem-z+1)/2;j<z && j<=rem-z-4;j++)
        (sw?extra:four)+=gain<4>(n,b,{p,q,z,j});
  }
  cout<<n<<" "<<b<<" "<<triple<<" "<<four<<" "<<extra<<" "<<double(triple+four+extra)/U/n<<endl;
}
// The signed row on the larger first marks uses interval arithmetic
// on all q in [1/4,5/8]. Coordinates are left endpoints in grid units.
I correction(I p){
  if(2*p>=N)return 0;
  I total=0;
  for(I q=N/4;q<5*N/8;q++){
    I w=0;
    if(q<p){
      if(p+2*q>=N)w=max<I>(0,7805*N-19805*(p+1)+4195*q);
    }else if(p+q<N){
      w=12000*max<I>(0,N-2*(q+1))-4195*(N-p-q);
      if(q==p||q+p+2>N)w=min<I>(0,w);
    }
    total+=floorDiv(w*K,w>=0?q+1:q);
  }
  return total;
}
int main(int argc,char**){
  check(n0,4195,true);
  I baseline=0,loss=0,marks=0,charge=0;
  for(I i=1;i<N;i++){
    I v0=baseline+marks, d0=loss+charge;
    if(i>=3*N/8){
      I v=(4195*(N-i-1)-12000*max<I>(0,N-2*i))*K+correction(i);
      baseline+=floorDiv(Wide(v)*U,1000*K*N*(i+1));
      loss+=ceilDiv(Wide(N-i-1)*U,N*(i+1));
    }
    marks+=floorDiv(credit[i/ratio],N);
    charge+=ceilDiv(slope[i/ratio],N);
    if(argc>1)cerr<<i<<" "<<baseline+marks-v0<<" "<<loss+charge-d0<<"\n";
  }
  cout<<"scale "<<U<<" baseline "<<baseline<<" loss "<<loss<<" marked "<<marks<<" loss "<<charge<<endl;
  assert(baseline+marks>1195*(U/1000));
  assert(loss+charge<U);
}
