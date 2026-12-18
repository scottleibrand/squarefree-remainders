// For n=2*x+1 find pairs of events at x-2^i, x-2^j with i>j.
// Carry the last G odd positions into the next chunk, including across pages.
#include "common.hpp"
constexpr U page=1ULL<<46,strip=1ULL<<39;
constexpr I chunk=1U<<29,G=8192;
struct Search{
    U start,end;
    I Z,lo,mid,hi;
    vector<I> ps;
    vector<Divisor> tests;
    vector<vector<I>> bins;
    vector<vector<U>> far;
    vector<I> carry,head,jump,prev,candidates,buf;
    I tag=1;
    U events=0,checksum=0,pairs=0,found=0;
    Search(U a,U b,I z):start(a/2),end(b/2),Z(z),ps(primes_to(isqrt(b-1))),
      bins(strip/chunk),far(page/strip),head((chunk/G)+4),jump(G+1){
        require(start>=G&&end>start&&a%2&&b%2&&z>=3,"range");
        auto after=[&](U t){return I(upper_bound(ps.begin(),ps.end(),t)-ps.begin());};
        lo=after(Z);mid=max(lo,after(1U<<20));hi=max(mid,after(1U<<23));
        for(I j=1;j<lo;j++){U p=ps[j];tests.emplace_back(p*p);}
        for(I x=1;x<=G;x*=2)for(I y=1;y<x;y*=2){
            require(!jump[x-y],"difference");jump[x-y]=x;
        }
        double prob=0;
        for(I j=lo;j<ps.size();j++)prob+=1.0/(double(ps[j])*ps[j]);
        for(auto& b:bins)b.reserve(size_t(min<U>(chunk,end-start+G)*prob*1.125+96));
        cout<<"run H14 "<<a<<" "<<b<<" "<<Z<<" primes "<<ps.size()<<endl;
    }
    void scatter_far(U base,U width){
        for(auto& b:far)b.clear();
        for(I j=mid;j<hi;j++){
            U p=ps[j],q=p*p,h=q/2;
            if(h>=base+width)break;
            U r=base%q,off=h<r?h+q-r:h-r;
            for(U v=off;v<width;v+=q)far[v>>39].push_back(v&(strip-1));
        }
        if(hi==ps.size())return;
        U p0=ps[hi],stop=2*(base+width)-1,last=stop/(p0*p0);
        auto less=[](U p,U v){return p*p<v;};
        for(U d=1;d<=last;d+=2){
            auto first=lower_bound(ps.begin()+hi,ps.end(),2*base/d+1,less);
            U top=stop/d;
            for(auto i=first;i!=ps.end();i++){
                U p=*i;if(p*p>top)break;
                U v=(d*p*p)/2-base;
                far[v>>39].push_back(v&(strip-1));
            }
        }
    }
    void scatter(U base,U width,const vector<U>& other){
        for(auto &b:bins)b.clear();
        for(U v:other)bins[v>>29].push_back(v&(chunk-1));
        for(I j=lo;j<mid;j++){
            U p=ps[j],q=p*p,h=q/2;
            if(h>=base+width)break;
            U r=base%q,off=h<r?h+q-r:h-r;
            for(U v=off;v<width;v+=q)bins[v>>29].push_back(v&(chunk-1));
        }
    }
    bool member(I v)const{
        for(I j=head[1+(v>>13)];j>=tag;j=prev[j-tag])if(buf[j-tag]==v)return true;
        return false;
    }
    void possible(U base,I x){
        U n=2*(base+x-G)+1;
        if(n/2<start)return;
        pairs++;
        for(I s=1;s<=G;s*=2)if(!member(x-s)&&!any_small(tests.data(),tests.size(),n-2*s))return;
        cout<<"found "<<n<<endl;found++;
    }
    void check(U base,I width,const vector<I>& bin){
        require(bin.size()+carry.size()<UINT32_MAX,"too many events");
        I count=bin.size()+carry.size();
        if(tag>UINT32_MAX-count){tag=1;fill(head.begin(),head.end(),0);}
        if(buf.size()<count){buf.resize(count+64);prev.resize(count+64);candidates.resize(count+64);}
        I cc=carry.size();
        copy(carry.begin(),carry.end(),buf.begin());carry.clear();
        events+=bin.size();U sum=0;
        for(I i=0;i<bin.size();i++){
            I v=bin[i];sum+=v;buf[cc+i]=v+G;
            if(v+G>=width)carry.push_back(v+G-width);
        }
        checksum+=base*bin.size()+sum;
        I nc=0;
        for(I i=0;i<count;i++){
            I c=buf[i]>>13;
            I left=head[c],here=head[c+1],right=head[c+2];
            prev[i]=here;candidates[nc]=i;
            nc+=max({left,here,right})>=tag;
            head[c+1]=i+tag;
        }
        for(I a=0;a<nc;a++){
            I i=candidates[a],u=buf[i],c=u>>13;
            for(I b=c;b<=c+2;b++)for(I j=head[b];j>=tag;j=prev[j-tag]){
                if(j-tag>=i)continue;
                I v=buf[j-tag],w=min(u,v),d=max(u,v)-w;
                if(d>=G||!jump[d])continue;
                I x=w+jump[d];
                if(x>=G&&x<width+G)possible(base,x);
            }
        }
        tag+=count;
    }
    void run(){
        Timer t;
        for(U base=start-G;base<end;base+=page){
            U width=min(page,end-base);scatter_far(base,width);
            for(U j=0;j<width;j+=strip){
                U len=min(strip,width-j);scatter(base+j,len,far[j>>39]);
                for(U a=0;a<len;a+=chunk)check(base+j+a,min<U>(chunk,len-a),bins[a>>29]);
            }
            cout<<"H "<<base+width<<" "<<events<<" "<<checksum<<" "<<pairs<<" "<<found<<" "<<t.seconds()<<endl;
        }
        U a=start-G,b=end,ct=0,cs=0;
        for(U p:ps)if(p>Z){
            U q=p*p,j=((2*b-1)/q+1)/2,k=(2*a/q+1)/2;
            ct+=j-k;cs+=U((T(q)*(T(j)*j-T(k)*k)-(j-k))/2);
        }
        require(events==ct&&checksum==cs,"moments");
        cout<<"complete H "<<events<<" "<<checksum<<" "<<pairs<<" "<<found<<endl;
    }
};
int main(int argc,char** argv){
    if(argc==1)Search(16385,N+2,40000).run();
    else if(argc==4)Search(stoull(argv[1]),stoull(argv[2]),stoul(argv[3])).run();
    else return 2;
}
