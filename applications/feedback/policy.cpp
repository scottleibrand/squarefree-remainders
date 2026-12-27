// Build two decision tables. Neither uses the input's bit length.
// 4-probe state = small phase, 3-probe state adds two short failure labels.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using u64=std::uint64_t;
using u32=std::uint32_t;
using u8=unsigned char;
constexpr unsigned P=9*25*49;
constexpr unsigned p[]={11,13,17,19,23,29,31,37,41,43,47};
constexpr unsigned K=12;
std::array<std::array<unsigned,36>,P> table;
std::vector<u64> square;
inline bool bad(u64 i){ return (square[i/64]>>(i%64))&1; }
inline unsigned code(u64 i){
    for(unsigned t=0;t<K-1;t++)if((2*i+1)%(p[t]*p[t])==0)return t;
    return K-1;
}
int main(int argc,char**argv){
   assert(argc==2);
   constexpr unsigned B=34;
   for(unsigned i=0;i<P;i++){
      unsigned j=0;
      for(unsigned e=1;e<B;e++){
         auto m=2*int(i)+1-(1LL<<e);
         if(m%9&&m%25&&m%49)table[i][j++]=e;
      }
      assert(table[i][0] && table[i][0]<=4 && table[i][1]>table[i][0]);
   }
   const u64 end=u64(1)<<(B-1);
   square.resize(end/64);
   for(u64 q=11;q*q<2*end;q+=2){
      // An unmarked position is non-squarefree iff such a square divides it.
      for(u64 i=q*q/2;i<end;i+=q*q)square[i/64]|=u64(1)<<(i%64);
   }
   constexpr u32 allowed=~3U;
   std::vector<u32> triple(P*K*K,allowed);
   std::vector<std::array<u32,32>> fourth(P);
   for(auto& f:fourth)f.fill(allowed);
   u64 a=0,b=0;
   auto process=[&](u64 i){
      unsigned phase=i%P;
      auto& t=table[phase];
      auto x=u64(1)<<(t[0]-1),y=u64(1)<<(t[1]-1);
      assert(i>=x);
      if(!bad(i-x))return;
      a++;
      assert(i>=y);
      if(!bad(i-y))return;
      b++;
      unsigned L=std::bit_width(i);
      u32 mask=0;
      for(int k=2;k<32 && t[k] && t[k]<=L;k++)
         if(!bad(i-(u64(1)<<(t[k]-1)))) mask|=1U<<k;
      assert(mask);
      triple[(phase*K+code(i-x))*K+code(i-y)]&=mask;
      for(u32 m=allowed&~mask;m;m&=m-1)fourth[phase][std::countr_zero(m)]&=mask;
   };
   for(u64 i=1;i<64;i++)process(i);
   for(u64 b=1;b<end/64;b++){
      u64 x=square[b],y=square[b-1];
      u64 m=(x<<1)|(x<<2)|(x<<4)|(x<<8)|(y>>63)|(y>>62)|(y>>60)|(y>>56);
      while(m){
          process(64*b+std::countr_zero(m));
          m&=m-1;
      }
   }
   printf("after one and two %llu %llu\n",(unsigned long long)a,(unsigned long long)b);
   auto f=fopen(argv[1],"wb");assert(f);
   std::array<unsigned,33> freq{};
   for(auto r:triple){
      assert(r);
      unsigned i=std::countr_zero(r);
      assert(i<32 && i>=2);
      ++freq[i+1];
      assert(fputc(i+1,f)>=0);
   }
   printf("third probe, counts of table entries by rank including default\n");
   for(unsigned i=3;i<=32;i++)if(freq[i])printf("%u %u\n",i,freq[i]);
   unsigned largest=0,changed=0,tweaked=0;
   for(auto &r:fourth){
      int i=0,j=0;
      for(int u=3;u<32 && !i;u++) for(int v=2;v<u;v++)if((r[v]>>u)&1){
          i=v+1;j=u+1;break;
      }
      assert(i>0 && j>0);
      assert(fputc(i,f)>=0 && fputc(j,f)>=0);
      if(i>3)tweaked++;
      if(j>4)changed++;
      largest=std::max(largest,unsigned(j));
   }
   assert(fclose(f)==0);
   printf("four-probe table, latest rank %u changed from (3,4) %u changed from 3 %u\n",largest,changed,tweaked);
}
