// Check the actual policy without relying on its generating search.
// Enumerate failed first remainders. The first unmarked exponent is <=4.
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using U=std::uint64_t;
constexpr U N=U(1)<<34, M=11025;
std::vector<U> square(N/128);
bool skip(U m){return !(m%9&&m%25&&m%49);}
bool bad(U m){return (square[m/128]>>((m/2)%64))&1;}
int code(U m){
   int k=0;
   for(U s:{121,169,289,361,529,841,961,1369,1681,1849,2209}){
     if(!(m%s))return k;
     k++;
   }
   return k;
}
int main(int argc,char**argv){
   assert(argc==2);
   auto input=fopen(argv[1],"rb");
   assert(input);
   std::vector<unsigned char> triple(144*M),extra(2*M);
   assert(fread(triple.data(),1,triple.size(),input)==triple.size());
   assert(fread(extra.data(),1,extra.size(),input)==extra.size());
   assert(fgetc(input)==EOF);
   assert(fclose(input)==0);
   for(auto k:triple)assert(k>=3 && k<=17);
   for(unsigned i=0;i<M;i++)assert(3<=extra[2*i] && extra[2*i]<extra[2*i+1] && extra[2*i+1]<=7);
   std::vector<U> primes;
   for(U p=3;p*p<N;p+=2){
     bool ok=true;
     for(U q:primes){
        if(q*q>p)break;
        if(p%q==0){ok=false;break;}
     }
     if(!ok)continue;
     primes.push_back(p);
     if(p>=11)for(U m=p*p;m<N;m+=2*p*p)square[m/128]|=U(1)<<((m/2)%64);
   }
   for(U n=3;n<=32;n+=2){
     U v=2;
     while(v<n && skip(n-v))v*=2;
     assert(v<n && !bad(n-v));
   }
   U a=0,b=0,c=0,d=0;
   for(U j=0;j<square.size();j++){
     for(U t=square[j];t;t&=t-1){
       U m=128*j+2*std::countr_zero(t)+1;
       if(skip(m))continue;
       for(U v=2;v<=16;v*=2){
         U n=m+v;
         if(n>=N)continue;
         U w=2;
         while(w<v && skip(n-w))w*=2;
         if(w!=v)continue;
         a++;
         w*=2;
         while(w<n && skip(n-w))w*=2;
         assert(w<n);
         if(!bad(n-w))continue;
         b++;
         U phase=(n%22050)/2;
         U l=extra[2*phase],r=extra[2*phase+1];
         U s=triple[144*phase+12*code(m)+code(n-w)];
         bool win3=false,win4=false,win6=false;
         int z=0;
         for(U v2=2;v2<n;v2*=2){
           if(skip(n-v2))continue;
           z++;
           if(!bad(n-v2)){
              if(U(z)==s)win3=true;
              if(U(z)==l || U(z)==r)win4=true;
              if(z<=5 || z==8)win6=true;
           }else if(z==3)c++;
           if(win3&&win4&&win6)break;
         }
         if(!(win3&&win4&&win6)){printf("miss %llu\n",(unsigned long long)n);d++;}
       }
     }
   }
   printf("first losses %llu second losses %llu first three losses %llu policy misses %llu\n",
     (unsigned long long)a,(unsigned long long)b,(unsigned long long)c,(unsigned long long)d);
   assert(a==260486244 && b==6828263 && c==155354 && d==0);
}
