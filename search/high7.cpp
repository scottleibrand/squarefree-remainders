// For n=36x+7, group large-square events with identical x by exponent.
#include "common.hpp"
constexpr U page=1ULL<<41,strip=1ULL<<34;
constexpr I chunk=1U<<24,cells=1U<<15;
struct Route {U q;array<U,10> start;};
struct High {
    U first,end;
    I Z;
    vector<I> primes;
    vector<Route> small,middle;
    vector<Divisor> tests;
    vector<vector<I>> bins;
    vector<vector<U>> far;
    vector<I> head,next,candidates;
    I hi=0,stamp=1;
    array<I,36> shiftsAt{};
    U events=0,sum=0,pairs=0,emitted=0;
    High(U a,U b,I z):first((a+28)/36),end((b+28)/36),Z(z),primes(primes_to(isqrt(b-1))),
        bins(strip/chunk),far(page/strip),head(cells){
        require(a>2048&&a<b&&z>=3,"range");
        for(I i=0;i<10;i++)shiftsAt[(3607-shifts7[i])%36]|=1U<<i;
        for(U p:primes){
            if(p>max<U>(Z,1ULL<<21))break;
            hi++;
            if(p<5)continue;
            U q=p*p;
            if(p<=Z){tests.emplace_back(q);continue;}
            Route r{q,{}};
            for(I i=0;i<10;i++){
                U t=shifts7[i],m=1;
                while((q*m+t)%36!=7)m++;
                U x=(q*m+t-7)/36;
                require(m<=36&&x<q,"progression");r.start[i]=x;
            }
            if(p<=(1ULL<<17))small.push_back(r);
            else middle.push_back(r);
        }
        for(auto &v:bins)v.reserve(900);
        cout<<"run H7 "<<a<<" "<<b<<" "<<Z<<" primes "<<primes.size()<<endl;
    }
    void big_hits(U base,U w){
        for(auto &b:far)b.clear();
        for(const auto &r:middle){
            U q=r.q,off=base%q;
            for(I i=0;i<10;i++){
                U z=r.start[i],v=z<off?z+q-off:z-off;
                for(;v<w;v+=q)far[v>>34].push_back(((v&(strip-1))<<4)|i);
            }
        }
        if(hi==primes.size())return;
        U lo=36*base+7-2048,top=36*(base+w-1)+6;
        U p0=primes[hi],last=top/(p0*p0);
        auto less=[](U p,U q){return p*p<q;};
        for(U d=1;d<=last;d++){
            if(d%4==0)continue;
            U upper=top/d;
            auto it=lower_bound(primes.begin()+hi,primes.end(),(lo-1)/d+1,less);
            for(;it!=primes.end();++it){
                U p=*it,q=p*p;
                if(q>upper)break;
                U y=d*q;
                for(I h=shiftsAt[y%36];h;h&=h-1){
                    I i=countr_zero(h);
                    U v=(y+shifts7[i]-7)/36-base;
                    if(v<w)far[v>>34].push_back(((v&(strip-1))<<4)|i);
                }
            }
        }
    }
    void little_hits(U base,U width,const vector<U>& others){
        for(auto &b:bins)b.clear();
        for(U v:others)bins[v>>28].push_back(I(v&((U(chunk)<<4)-1)));
        for(const auto &r:small){
            U q=r.q,off=base%q;
            for(I i=0;i<10;i++){
                U z=r.start[i],v=z<off?z+q-off:z-off;
                for(;v<width;v+=q)bins[v>>24].push_back((I(v&(chunk-1))<<4)|i);
            }
        }
    }
    void check(U base,const vector<I>& data){
        require(data.size()<UINT32_MAX,"too many hits");
        I n=data.size();
        if(stamp>UINT32_MAX-n){stamp=1;fill(head.begin(),head.end(),0);}
        if(next.size()<n){next.resize(n+64);candidates.resize(n+64);}
        U local=0;I total=0;
        for(I j=0;j<n;j++){
            I v=data[j]>>4;local+=v;
            I index=v&(cells-1),prior=head[index];
            next[j]=prior;candidates[total]=j;total+=prior>=stamp;head[index]=stamp+j;
        }
        events+=n;sum+=base*n+local;
        for(I j=0;j<total;j++){
            I i=candidates[j],v=data[i]>>4,h=1U<<(data[i]&15);
            bool pair=false;
            for(I a=next[i];a>=stamp;a=next[a-stamp]){
                I y=data[a-stamp];
                if((y>>4)==v&&y!=data[i]){pairs++;pair=true;}
            }
            if(!pair)continue;
            U value=36*(base+v)+7;
            for(I a=head[v&(cells-1)];a>=stamp;a=next[a-stamp])
                if((data[a-stamp]>>4)==v)h|=1U<<(data[a-stamp]&15);
            bool ok=true;
            for(I t=1023^h;t;t&=t-1){
                U x=value-shifts7[countr_zero(t)];
                if(!any_small(tests.data(),tests.size(),x)){ok=false;break;}
            }
            if(ok){cout<<"found "<<value<<endl;emitted++;}
        }
        stamp+=n;
    }
    void run(){
        Timer t;
        for(U base=first;base<end;base+=page){
            U width=min(page,end-base);big_hits(base,width);
            for(U j=0;j<width;j+=strip){
                U len=min(strip,width-j);little_hits(base+j,len,far[j>>34]);
                for(U a=0;a<len;a+=chunk)check(base+j+a,bins[a>>24]);
            }
            cout<<"H "<<base+width<<" "<<events<<" "<<sum<<" "<<pairs<<" "<<emitted<<" "<<t.seconds()<<endl;
        }
        cout<<"complete H "<<events<<" "<<sum<<" "<<pairs<<" "<<emitted<<endl;
    }
};
int main(int argc,char**argv){
    if(argc==1)High(2049,P+1,22000).run();
    else if(argc==4)High(stoull(argv[1]),stoull(argv[2]),stoul(argv[3])).run();
    else return 2;
}
