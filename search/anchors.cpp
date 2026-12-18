// Reconstructed low-prime progression sieve. All arithmetic up to 2^62.
// Enumerate the largest chosen witnesses in three rank cases.
#include "common.hpp"
#ifdef __AVX512F__
#include <immintrin.h>
#endif
U inverse(U a,U m){
    int64_t u=1,v=0;
    U b=m;
    while(b){U q=a/b;U t=a-q*b;a=b;b=t;auto w=u-int64_t(q)*v;u=v;v=w;}
    require(a==1,"not coprime");return u<0?u+m:u;
}
U plusmod(U a,U b,U m){U v=a+b;return v>=m?v-m:v;}
struct Step{
    array<I,16> target{};
    U reciprocal,inv;
    I m;
    I mod(U n)const{
        U z=n-U((T(n)*reciprocal)>>64)*m;
        return z>=m?z-m:z;
    }
};
template<bool cls> struct Scan{
    static constexpr I K=cls?10:14,need=cls?9:10,base=cls?36:2;
    I Z,X,Y,omit,count,required,lowest,cut,shard,parts;
    char which;
    vector<I> primes;
    vector<Step> steps;
    vector<Divisor> divs;
    vector<vector<I>> invtab;
    array<I,4> sel{};
    array<I,9> three{};
    U bound0,bound,period,add[4][K],origin;
    U sets=0,calls=0,periodSum=0,origins=0,positions=0,tested=0,emitted=0;
    Timer timer;
    static constexpr I block=1<<17;
    array<unsigned char,block> buf;
    static I shift(I j){return cls?shifts7[j]:2U<<j;}
    Scan(char w,I z,I x,I y,U a,U b,I h,I l):Z(z),X(x),Y(y),shard(h),parts(l),which(w),bound0(a),bound(b){
        require(h<l&&z<=40000&&z>x&&x>y&&a<b&&a>shift(K-1)&&b<(1ULL<<62),"limits");
        require(w=='A'||w=='B'||w=='C',"branch");
        omit=w!='A';count=w-'A'+2;required=need-omit-count;
        cut=(!cls&&w!='A')?3:6;
        primes=primes_to(z);primes.erase(primes.begin(),primes.begin()+2);
        for(U p:primes)divs.emplace_back(p*p);
        steps.resize(primes.size());
        if(!cls)for(I j=0;j<K;j++)three[shift(j)%9]|=1<<j;
        if(w=='A'){
            invtab.resize(primes.size());
            for(I i=0;i<primes.size();i++){
                U p=primes[i];invtab[i].resize(i);
                for(I j=0;j<i;j++){
                    U m=U(primes[j])*primes[j];
                    invtab[i][j]=inverse(p*p%m,m);
                }
            }
        }
        cout<<"run "<<w<<" "<<K<<" "<<z<<" "<<x<<" "<<y<<" "<<a<<" "<<b<<" "<<h<<" "<<l<<endl;
    }
    void check(U n,I mask){
        tested++;
        I miss=0,budget=1+omit;
        if(!cls)mask&=~three[n%9];
        for(I v=mask;v;v&=v-1){
            if(!any_small(divs.data(),lowest,n-shift(countr_zero(v)))){
                if(!budget)return;
                --budget;miss|=v&-v;
            }
        }
        if(popcount(miss)>1){
            bool ok=false;
            for(I v=miss;v;v&=v-1)
                if(any_small(divs.data()+lowest,divs.size()-lowest,n-shift(countr_zero(v)))){ok=true;break;}
            if(!ok)return;
        }
        cout<<"found "<<n;
        I gaps=0;
        for(I j=0;j<K;j++){
            U t=n-shift(j),w=0;
            if(!cls&&t%9==0)w=3;
            else for(U p:primes)if(t%(p*p)==0){w=p;break;}
            cout<<" "<<w;gaps+=!w;
        }
        cout<<'\n';require(gaps<=1,"missing witnesses");emitted++;
    }
    void sieve(U a,I len,I mask){
        memset(buf.data(),128-(required-2),len);
        for(I i=2;i<lowest;i++){
            const Step& s=steps[i];
            I o=s.mod(U(s.mod(a))*s.inv);
#ifdef __AVX512F__
            if(s.m>=len){
                auto v=_mm512_sub_epi32(_mm512_loadu_si512(s.target.data()),_mm512_set1_epi32(o));
                auto y=_mm512_mask_add_epi32(v,_mm512_cmplt_epi32_mask(v,_mm512_setzero_si512()),v,_mm512_set1_epi32(s.m));
                I hits=mask&_mm512_cmplt_epu32_mask(y,_mm512_set1_epi32(len));
                for(;hits;hits&=hits-1){
                    I x=s.target[countr_zero(hits)];buf[x>=o?x-o:x+s.m-o]++;
                }
                continue;
            }
#endif
            for(I v=mask;v;v&=v-1){
                I x=s.target[countr_zero(v)];
                for(I j=x>=o?x-o:x+s.m-o;j<len;j+=s.m)buf[j]++;
            }
        }
        I j=0;
        for(;j+8<=len;j+=8){
            U v;memcpy(&v,buf.data()+j,8);
            if(v&0x8080808080808080ULL)for(I i=j;i<j+8;i++)if(buf[i]>=128)check(a+i*period,mask);
        }
        for(;j<len;j++)if(buf[j]>=128)check(a+j*period,mask);
    }
    void visit(U a,I mask){
        calls++;origins+=a;
        if(a>=bound)return;
        if(a<bound0){
            a+=period*(1+(bound0-1-a)/period);
            if(a>=bound)return;
        }
        U total=1+(bound-1-a)/period;positions+=total;
        while(total){
            I len=min<U>(total,block);
            if(len<=cut)for(I j=0;j<len;j++)check(a+j*period,mask);
            else sieve(a,len,mask);
            total-=len;a+=len*period;
        }
    }
    template<I j> void assign(U a,I mask){
        for(I v=mask;v;v&=v-1){
            U b=plusmod(a,add[j][countr_zero(v)],period);
            I left=mask^(v&-v);
            if(j+1==count)visit(b,left);
            else if constexpr(j<3)assign<j+1>(b,left);
        }
    }
    void progression(){
        if(sets++%parts!=shard)return;
        T t=base;
        for(I j=0;j<count;j++){U p=primes[sel[j]];t*=p*p;}
        require(t<(T(1)<<63),"period overflow");period=t;periodSum+=period;
        lowest=sel[count-1];require(lowest>=required,"rank");
        U u=period/base;origin=u*(inverse(u%base,base)*(cls?7:1)%base);
        for(I j=0;j<count;j++){
            U p=primes[sel[j]],m=p*p,b=period/m;
            U v=b*inverse(b%m,m);
            for(I h=0;h<K;h++)add[j][h]=T(v)*shift(h)%period;
        }
        if(1+(bound-bound0-1)/period>cut){
            for(I j=2;j<lowest;j++){
                Step& s=steps[j];U p=primes[j],m=p*p;
                s.m=m;s.reciprocal=UINT64_MAX/m;
                if(which=='A'){
                    U inv=U(invtab[sel[0]][j])*invtab[sel[1]][j]%m;
                    if constexpr(cls)inv=inv*inverse(36%m,m)%m;
                    else inv=(inv+(inv&1)*m)/2;
                    s.inv=inv;
                }else s.inv=inverse(period%m,m);
                for(I h=0;h<K;h++)s.target[h]=s.mod(s.inv*shift(h));
            }
        }
        assign<0>(origin,(1U<<K)-1);
    }
    void stats(string label){
        cout<<label<<" "<<which<<" "<<primes.size()<<" sets "<<sets<<" calls "<<calls<<" periods "<<periodSum
            <<" origins "<<origins<<" positions "<<positions<<" tested "<<tested<<" emitted "<<emitted<<" seconds "<<timer.seconds()<<endl;
    }
    void choose(I pos,I until){
        if(pos==count){progression();return;}
        I lower=which=='A'?X:which=='B'?Y:0;
        I upper=which=='A'?Z:which=='B'?X:pos<2?X:Y;
        for(I i=need-omit-pos-1;i<until&&primes[i]<=upper;i++){
            if(primes[i]<=lower)continue;
            sel[pos]=i;choose(pos+1,i);
            if(!pos&&i%32==0)stats("working");
        }
    }
    void run(){choose(0,primes.size());stats("complete");}
};
int main(int argc,char**argv){
    if(argc!=10)return 2;
    auto run=[&]<bool cls>(){Scan<cls>(argv[1][0],stoul(argv[3]),stoul(argv[4]),stoul(argv[5]),stoull(argv[6]),stoull(argv[7]),stoul(argv[8]),stoul(argv[9])).run();};
    if(string(argv[2])=="14")run.operator()<false>();else if(string(argv[2])=="7")run.operator()<true>();else return 2;
}
