// Independent finite witness checker for ProofGrid, using residual-first
// traversal, direct pair sums and cross multiplication. Assertions required.
#ifdef NDEBUG
#error "Assertions required"
#endif
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using Z=int64_t;
using W=__int128_t;
constexpr Z n=1024, N=32768, U=1000000000000LL, H=1000000000;
Z val[n],cost[n],cells[2],positive[2];
Z down(W a,Z b) {
  assert(b>0);
  W t=a/b-(a%b<0);
  assert(t*b<=a && a<(t+1)*b && t>=INT64_MIN && t<=INT64_MAX);
  return Z(t);
}
Z up(W a,Z b){return -down(-a,b);}

// y is twice the location. A pair contributes 3 times the lesser
// of its two doubled distances to the boundary, if both are positive.
template<int k>
Z exact(const array<int,1<<k>& starts,int s,int y) {
  int h[1<<k],used=0;
  for(int a:starts) {
    int l=y-2*a;
    if(l>0 && l<2*s)h[used++]=min(l,2*s-l);
  }
  int t=0;
  for(int i=0;i<used;i++){
    t+=h[i];
    for(int j=0;j<i;j++)t+=2*min(h[i],h[j]);
  }
  return 3*t;
}

template<int k> void box(array<int,k> x,int r) {
  const int p=x[0],q=x[1];
  if(2*p>=n)return;
  if(8*p>=3*n){
    if(2*q<n-p)return;
    if(12000*(n-2*p-2)<4195*(n-p-1-q))return;
  }
  int s=n;
  Z den=1;
  for(int i=0;i<k;i++){
    assert(x[i]>=1 && (i==0 || x[i]<x[i-1]));
    s-=x[i]+1;
    assert(s>=0);
    den*=x[i]+1;
  }
  assert(s==r-k && r<=x.back());
  // Child indices at depth three are disjoint across the two cases.
  if(k==4)assert(2*x[2]+4<=n-p-q);
  else assert(2*x[2]>=n-p-q);
  ++cells[k-3];
  array<int,1<<k> lo{},hi{};
  int v[10],cnt=0;
  for(int m=0;m<(1<<k);m++){
    for(int i=0;i<k;i++)if(m>>i&1)lo[m]+=x[i];
    int size=__builtin_popcount(m);
    hi[m]=lo[m]+size;
    if(size==1 || (k==4 && size==2))v[cnt++]=hi[m];
  }
  assert(cnt==(k==4?10:3));
  Z best=4195*s/1000;
  for(int i=0;i<cnt;i++)for(int j=i;j<cnt;j++){
    int y=v[i]+v[j]+s;
    if(y<=n && v[i]*2<y && v[j]*2<y)best=max(best,exact<k>(hi,s,y));
  }
  Z g=best-exact<k>(lo,r,n);
  if(g<=0)return;
  ++positive[k-3];
  // With D = (p+1)/n times the other upper indices, these
  // cross products certify Tree.endpoint. All other cells omitted.
  Z a=down(W(g)*U,den),d=up(W(s)*U,den);
  assert(W(a)*den<=W(g)*U && W(d)*den>=W(s)*U);
  val[p]+=a;cost[p]+=d;
}

int main(int argc,char**){
  for(int r=3;4*r<=n;r++)
    for(int z=r;3*z+r<n;z++)
      for(int q=z+1;2*q+z+r<n;q++)
        box<3>({int(n-r-z-q),q,z},r);
  for(int r=4;5*r<=n;r++)
    for(int j=r;4*j+r<n;j++)
      for(int z=j+1;z<=j+r-4 && 3*z+j+r<n;z++)
        for(int q=z+1;2*q+z+j+r<n;q++)
          box<4>({int(n-r-j-z-q),q,z,j},r);
  for(int k=0;k<2;k++)cout<<k+3<<" marks "<<cells[k]<<" cells "<<positive[k]<<" retained"<<endl;
  Z A=0,D=0,M=0,B=0;
  for(Z i=N-1;i>0;--i){
    Z p=i*n/N;
    assert(N*p<=i*n && (i+1)*n<=(p+1)*N);
    Z v0=A+M, d0=D+B;
    M+=down(val[p],N); B+=up(cost[p],N);
    if(8*i>=3*N){
    Z numerator=4195*(N-i-1)-12000*max<Z>(0,N-2*i);
    W row=W(numerator)*H/1000;
    if(2*i<N)for(Z j=5*N/8-1;4*j>=N;--j){
      if(i+j>=N)continue;
      if(j+1<=i){
        Z J=12000*(N-2*i-2)-4195*(N-i-1-j);
        if(i+2*j<N || J<=0)continue;
        Z v=down(W(J)*H,1000*(j+1));
        assert(v>=0 && W(v)*(j+1)*1000<=W(J)*H);
        row+=v;
      }else{
        Z h=12000*max<Z>(0,N-2*j-2)-4195*(N-i-j);
        Z v=min(down(W(h)*H,1000*j),down(W(h)*H,1000*(j+1)));
        if(!(i+1<=j && i+j+2<=N))v=min<Z>(0,v);
        assert(W(v)*j*1000<=W(h)*H && W(v)*(j+1)*1000<=W(h)*H);
        row+=v;
      }
    }
    A+=down(row*U,N*H*(i+1));D+=up(W(N-i-1)*U,N*(i+1));
    }
    if(argc>1)cerr<<i<<" "<<A+M-v0<<" "<<D+B-d0<<"\n";
  }
  cout<<"A "<<A<<" D "<<D<<" M "<<M<<" B "<<B<<endl;
  assert(A==1123573627609 && D==355803832413 && M==72475267456 && B==7725671520);
  assert(A+M>1195*(U/1000) && D+B<U);
}
