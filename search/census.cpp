// Independent census of progression sizes and large-event moments.
// Tuples ascend. Extend residues a mod M by a + M*((shift-a)/M mod p^2).
// The production search uses simultaneous CRT coefficients in descending order.
#include "common.hpp"
struct Count {
    bool cls;
    I k,r,x,y,z;
    U a,b,base;
    vector<U> primes;
    I shifts[14];
    char branch;
    U sets=0,periods=0,calls=0,origins=0,positions=0;
    I idx[4];
    Count(bool c):cls(c),k(c?10:14),r(c?9:10),x(c?350:450),y(c?55:65),z(c?22000:40000),
        a(c?2049:16385),b(c?P+1:N+2),base(c?36:2){
        for(I i=0;i<k;i++)shifts[i]=c?shifts7[i]:2U<<i;
    }
    static U inv(U v,U m){
        // Euclid using coefficients reduced modulo m.
        U a=v%m,b=m,s=1,t=0;
        while(a>1){
            require(a!=0,"inverse");
            U u=b/a; b%=a; t=(t+m-u*s%m)%m;swap(a,b);swap(s,t);
        }
        return s;
    }
    void moments(){
        U limit=isqrt(b-1),count=0,sum=0,np=0;
        vector<unsigned char> sieve(limit/2+1);
        np++; // 2
        for(U p=3;p<=limit;p+=2){
            if(sieve[p>>1])continue;
            np++;
            for(U j=p*p;j<=limit;j+=2*p)sieve[j>>1]=1;
            if(p<=z){if(p>=5)primes.push_back(p);continue;}
            U q=p*p;
            if(!cls){
                U top=b/2;
                U n=top<=q/2?0:1+(top-1-q/2)/q;
                count+=n;sum+=U(T(n)*(q/2)+T(q)*n*(n-1)/2);
            }else{
                // q modulo 36 is invertible and determines the cofactor mod 36.
                U inverse=inv(q,36);
                for(I i=0;i<10;i++){
                    U s=shifts[i],d=((3607-s)%36)*inverse%36;
                    if(!d)d=36;
                    U last=(b-1-s)/q;
                    if(d>last)continue;
                    U n=(last-d)/36+1;
                    T first=(T(d)*q+s-7)/36;
                    require(first>=(a+28)/36,"lower");
                    count+=n;sum+=U(n*first+T(q)*n*(n-1)/2);
                }
            }
        }
        cout<<"H "<<np<<" "<<count<<" "<<sum<<endl;
    }
    struct Lift{
        U m,q,reciprocal,factor,t[14];
        U reduce(U v)const{
            U t=v-q*U((T(v)*reciprocal)>>64);
            return t>=q?t-q:t;
        }
        U off(U a)const{return reduce(reduce(a)*factor);}
        U next(U a,U off,I j)const{return a+m*(t[j]>=off?t[j]-off:t[j]+q-off);}
    } levels[4];
    template<int rank,int size> void assign(U origin,I mask,U period){
        const auto &l=levels[rank];
        U off=l.off(origin);
        for(I v=mask;v;v&=v-1){
            U h=l.next(origin,off,countr_zero(v));
            if constexpr(rank+1==size){
                origins+=h;calls++;
                if(h<b){
                    positions+=(b-1-h)/period+1;
                    if(h<a)positions-=(a-1-h)/period+1;
                }
            }else assign<rank+1,size>(h,mask^(v&-v),period);
        }
    }
    template<int rank,int size> void tuple(I start,U period){
        I maxp=branch=='A'?z:branch=='B'?x:rank<2?y:x;
        I minp=branch=='A'?x:branch=='B'?y:0;
        for(I j=start;j<primes.size()&&primes[j]<=maxp;j++){
            U p=primes[j];if(p<=minp)continue;
            Lift &l=levels[rank];
            l.m=period;l.q=p*p;l.reciprocal=UINT64_MAX/l.q;
            l.factor=inv(period,l.q);
            for(I i=0;i<k;i++)l.t[i]=(l.factor*shifts[i])%l.q;
            require(T(period)*l.q<(T(1)<<63),"period");
            U m=period*l.q;
            if constexpr(rank+1==size){
                sets++;periods+=m;assign<0,size>(cls?7:1,(1U<<k)-1,m);
            }else tuple<rank+1,size>(j+1,m);
        }
    }
    void run(){
        moments();
        for(char c:string("ABC")){
            branch=c;sets=periods=calls=origins=positions=0;
            if(c=='A')tuple<0,2>(r-2,base);
            if(c=='B')tuple<0,3>(r-4,base);
            if(c=='C')tuple<0,4>(r-5,base);
            cout<<c<<" "<<sets<<" "<<calls<<" "<<periods<<" "<<origins<<" "<<positions<<endl;
        }
    }
};
int main(int argc,char**argv){
    if(argc!=2||!(string(argv[1])=="7"||string(argv[1])=="14"))return 2;
    Count(string(argv[1])=="7").run();
}
