// Independent forward scan. Read the three compressed tables directly.
// Bit i marks a nonsquarefree 2*i+1, including the three presieve primes.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using U = std::uint64_t;
constexpr U phases=11025, end=U(1)<<33;
std::vector<unsigned char> read(const char* file, U count) {
    std::ifstream input(file,std::ios::binary);
    std::vector<unsigned char> v(count);
    input.read(reinterpret_cast<char*>(v.data()),count);
    assert(input && input.peek()==EOF);
    return v;
}
unsigned label(U x) {
    constexpr int primes[]={11,13,17,19,23,29,31,37,41,43,47};
    for(unsigned i=0;i<11;++i) if(x%(primes[i]*primes[i])==0) return i;
    return 11;
}
int main() {
    auto shared=read("receiver5.bin",25*phases);
    auto menu=read("receiver3.bin",3*phases);
    auto sender=read("sender3.bin",144*phases);
    std::vector<bool> bad(end);
    for(U d=3;d*d<2*end;d+=2)
        for(U i=d*d/2;i<end;i+=d*d) bad[i]=true;
    std::array<std::array<U,33>,phases> step{};
    for(U c=0;c<phases;++c) {
        int j=0;
        for(U v=1;v<end;v*=2) {
            U x=2*((c+phases-v%phases)%phases)+1;
            if(x%9 && x%25 && x%49) step[c][j++]=v;
        }
    }
    constexpr unsigned group[]={0,1,2,2,3,3,3,3,4,4,4,4};
    U first=0,both=0;
    for(U i=1;i<end;++i) {
        U c=i%phases;
        const auto& s=step[c];
        assert(s[0] && s[0]<=i);
        if(!bad[i-s[0]]) continue;
        ++first;
        assert(s[1] && s[1]<=i);
        if(!bad[i-s[1]]) continue;
        ++both;
        unsigned a=label(2*(i-s[0])+1),b=label(2*(i-s[1])+1);
        unsigned j=sender[144*c+12*a+b];
        assert(j<3);
        for(unsigned r:{shared[25*c+5*group[a]+group[b]],menu[3*c+j]}) {
            assert(r>=3 && r<=33 && s[r-1] && s[r-1]<=i);
            assert(!bad[i-s[r-1]]);
        }
    }
    assert(first==260486244 && both==6828263);
    std::printf("Inputs %llu, first losses %llu, double losses %llu, both policies pass\n",
        (unsigned long long)(end-1),(unsigned long long)first,(unsigned long long)both);
}
