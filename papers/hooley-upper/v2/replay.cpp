#include <algorithm>
#include <iostream>
#include <cassert>
#include <array>
using namespace std;
using I=long long;
using W=unsigned __int128;
constexpr int M=192,B=46*M;
int low[16385]; I X[B+1];
struct Term{I a,b,w;};
int main(){
 for(int k=8192;k<=16384;k++)cin>>low[k];
 array<Term,450> ts;
 for(auto &t:ts){cin>>t.a>>t.b>>t.w;assert(cin&&abs(t.a)<=28&&abs(t.b)<=14&&abs(t.w)<=2000000000);}
 for(int i=0;i<=B;i++)X[i]=i<M?i:I(M+i%M)<<(i/M-1);
 W counts[131073]={};
 for(int i=0;i<B;i++){
   I sum[B]={};
   for(auto t:ts){
    if(!t.a && !t.b)continue; // constant term has zero logarithm
    I l=min(X[i]*t.a,X[i+1]*t.a),r=max(X[i]*t.a,X[i+1]*t.a);
    for(int j=0;j<B;j++){
     I a=l+min(t.b*X[j],t.b*X[j+1]),b=r+max(t.b*X[j],t.b*X[j+1]);
     I x=t.w<0?max(0LL,max(a,-b)):max(-a,b);
     W y=W(x)*x+M*M;
     int s=0;
     if(y>=W(16384)<<64){s+=64;y>>=64;}
     if(y>=W(16384)<<32){s+=32;y>>=32;}
     if(y>=W(16384)<<16){s+=16;y>>=16;}
     if(y>=W(16384)<<8){s+=8;y>>=8;}
     while(y>=16384){s++;y>>=1;}
     sum[j]+=t.w*(low[int(y)+(t.w>0)]+512*s-low[9216]-1024+(t.w>0?1:-1));
    }
   }
   for(int j=0;j<B;j++){
    auto k=max(0LL,(-sum[j])/1000000000);
    assert(k<=131072);
    counts[k]+=W(X[i+1]-X[i])*(X[j+1]-X[j]);
   }
 }
 for(int k=0;k<=131072;k++)if(counts[k])cout<<k<<" "<<(I)(counts[k]>>64)<<" "<<(unsigned long long)counts[k]<<"\n";
}
