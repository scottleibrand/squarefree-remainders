// Each accepted height has an exact 324th-power certificate.
// Floating point only proposes the height. All comparisons and totals are exact.
#include <gmpxx.h>
#include <cmath>
#include <iostream>
#include <algorithm>
#include <vector>
#include <stdexcept>
using Z = mpz_class;
using I = long;
static_assert(sizeof(I)>=8);
Z power(const Z& x, unsigned n) {
    Z r;
    mpz_pow_ui(r.get_mpz_t(),x.get_mpz_t(),n);
    return r;
}
Z bracket(I x) { return Z(x)*x+1024; }
Z height(I a,I b,I c,I d) {
    Z num = power(bracket(2*b+2*d)*bracket(2*b),24)
          * power(bracket(3*b+2*d)*bracket(b+2*d)*bracket(3*b+d)*
                  bracket(std::max(b-c,d-a)),7);
    Z den = power(bracket(a+c)*bracket(a),168)
          * power(bracket(2*a+c)*bracket(c),49)
          * bracket(4*a+2*c)*bracket(2*c);
    // Coordinates in units of 1/32. The denominator has 360 more brackets.
    num <<= 3600;
    const Z unit=Z(1)<<128;
    if(num>=den) return unit;
    long n,m;
    double x=mpz_get_d_2exp(&n,num.get_mpz_t());
    double y=mpz_get_d_2exp(&m,den.get_mpz_t());
    double guess=std::exp2(128+(n-m+std::log2(x/y))/324);
    if(!(guess>0 && std::isfinite(guess))) throw std::runtime_error("invalid proposal");
    Z h=Z(guess*(1+1e-12))+1;
    if(h>=unit) return unit;
    if(power(h,324)*den < (num<<(128*324))) throw std::runtime_error("invalid height");
    return h;
}
int main() {
    std::vector<I> v{0};
    while(v.back()<(1L<<50)) {
        I step=1;
        while(64*step<=v.back()) step*=2;
        v.push_back(v.back()+step);
    }
    if(v.back()!=(1L<<50)) throw std::runtime_error("endpoint");
    Z sum=0;
    for(size_t i=1;i<v.size();i++) for(size_t j=1;j<v.size();j++) {
        I a=v[i-1],b=v[i],c=v[j-1],d=v[j];
        sum+=height(a,b,c,d)*(b-a)*(d-c);
    }
    if((sum<<81) > (Z("52932467367615531703514553")<<138))
        throw std::runtime_error("exceeds budget");
    std::cout<<v.size()-1<<" intervals per axis\n"<<sum<<" / 2^138\n";
}
