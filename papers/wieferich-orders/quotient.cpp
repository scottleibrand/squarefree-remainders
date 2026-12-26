// Independent check. Exhaust all h in the interval one by one.
// Test the necessary condition "N*h is a square" without dividing by h.
#include <string>
#include <iostream>
#include <vector>
#include <cassert>
using namespace std;
int main(){
    string digits;
    unsigned long long top;
    if(!(cin>>digits>>top))return 2;
    assert(top==2659564794426ULL);
    struct Test {int p;vector<bool> allowed;};
    vector<Test> checks;
    for(int p=499;p>=201;p-=2){
        bool prime=true;
        for(int j=2;j*j<=p;j++)if(p%j==0)prime=false;
        if(!prime)continue;
        vector<bool> qr(p),allow(p);
        for(int j=0;j<p;j++)qr[j*j%p]=true;
        int n=0;
        for(char d:digits)n=(10*n+d-'0')%p;
        for(int j=0;j<p;j++)allow[j]=qr[n*j%p];
        checks.push_back({p,allow});
    }
    int hit=0,count=0;
    for(unsigned long long h=1;h<=top;h+=14450){
        ++count;
        bool pass=true;
        for(auto &q:checks)if(!q.allowed[h%q.p]){pass=false;break;}
        hit+=pass;
    }
    cout<<"quotients "<<count<<" tests "<<checks.size()<<" possible square products "<<hit<<endl;
    return count==184052927&&hit==0?0:1;
}
