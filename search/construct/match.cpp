// Restricted permutation search. Reconstructed from the meet-in-the-middle method.
// Input: last obstructed exponent, then anchors for 3 and optionally 5, 7.
// Output: sample minimum within that family, never a global minimality claim.
#include "../common.hpp"
#include <gmpxx.h>
mpz_class integer(T n){
    return (mpz_class(U(n>>64))<<64)+U(n);
}
T inverse(T a,T b){
    mpz_class x,y=integer(a),z=integer(b);
    require(mpz_invert(x.get_mpz_t(),y.get_mpz_t(),z.get_mpz_t()),"inverse");
    mpz_class h=x>>64;return (T(h.get_ui())<<64)|x.get_ui();
}
T mulmod(T a,T b,T n){
    mpz_class x=(integer(a)*integer(b))%integer(n),h=x>>64;
    return (T(h.get_ui())<<64)|x.get_ui();
}
struct Search{
    I end,mask=0,n=0,t=0;
    vector<I> ps=primes_to(250);
    T L=1,R=1,lt[16][32]{},rt[16][32]{},start=0,inv=0;
    struct Node{T key,x;int prev;};
    vector<Node> items;
    vector<int> head;
    T bestD,bestA=0;
    U left=0,right=0,splits=0;
    Search(I e,const vector<I>& fixed):end(e){
        require(e<=25&&fixed.size()>=2&&fixed.size()<=4,"window");
        for(I i=0;i<=e;i++){
            bool free=true;
            for(I j=0;j<fixed.size();j++){
                I q=ps[j]*ps[j];require(fixed[j]<=end,"anchor");
                if((1U<<i)%q==(1U<<fixed[j])%q)free=false;
            }
            if(free)mask|=1U<<i;
        }
        n=popcount(mask);require(2<=n&&n<=16,"number free");
        t=n/2;I off=fixed.size();
        for(I j=0;j<n+off;j++){
            T &m=j<t+off?L:R;m*=ps[j]*ps[j];
        }
        require(L<(T(1)<<110)&&R<(T(1)<<104),"half modulus");
        inv=inverse(L,R);
        bestD=R;
        for(I j=0;j<n+off;j++){
            U q=ps[j]*ps[j];
            T m=j<t+off?L:R;
            T term=(m/q)*inverse(m/q,q);
            if(j<off)start=(start+mulmod(term,1U<<fixed[j],m))%m;
            else{
                if(j>=off+t)term=mulmod(term,inv,R);
                for(I i=0;i<=e;i++){
                    (j<off+t?lt:rt)[j-off][i]=term;
                    term+=term;if(term>=m)term-=m;
                }
            }
        }
        U fact=1;for(I i=2;i<=t;i++)fact*=i;
        items.reserve(fact);
        head.resize(max<U>(32,2*fact));
    }
    I bucket(T key)const{return I(key*head.size()/R);}
    T scaled[16][32]{},scaleStart;
    void left_side(I j,I remaining,T x,T key){
        if(!remaining){
            I b=bucket(key);int old=head[b];head[b]=items.size();
            items.push_back({key,x,old});left++;return;
        }
        for(I v=remaining;v;v&=v-1){
            I i=countr_zero(v);T y=x+lt[j][i],k=key+scaled[j][i];
            if(y>=L){y-=L;k+=R-1;}
            if(k>=R)k-=R;
            if(k>=R)k-=R;
            left_side(j+1,remaining^(v&-v),y,k);
        }
    }
    void right_side(I j,I remaining,T key){
        if(!remaining){
            right++;
            I b=bucket(key);T d=R,x=0;
            for(I pass=0;pass<=head.size();pass++){
                for(int a=head[b];a>=0;a=items[a].prev){
                    const auto& v=items[a];
                    if(pass==0&&v.key>key)continue;
                    T h=key>=v.key?key-v.key:key+R-v.key;
                    if(h<d||(h==d&&v.x<x)){d=h;x=v.x;}
                }
                if(d<R)break;
                b=b?b-1:head.size()-1;
            }
            if((d>0||x>(T(1)<<end))&&(d<bestD||(d==bestD&&x<bestA))){bestD=d;bestA=x;}
            return;
        }
        for(I v=remaining;v;v&=v-1){
            I i=countr_zero(v);T y=key+rt[j][i];
            right_side(j+1,remaining^(v&-v),y>=R?y-R:y);
        }
    }
    void run(){
        for(I j=0;j<t;j++)for(I i=0;i<=end;i++)scaled[j][i]=mulmod(lt[j][i],inv,R);
        scaleStart=mulmod(start,inv,R);
        for(I v=mask;v;v=(v-1)&mask)if(I(popcount(v))==t){
            splits++;fill(head.begin(),head.end(),-1);items.clear();
            left_side(0,v,start,scaleStart);right_side(t,mask^v,0);
        }
        require(bestD<R,"none");
        mpz_class hit=integer(bestA)+integer(L)*integer(bestD);
        cout<<"hit "<<end<<" "<<hit<<" splits "<<splits<<" left "<<left<<" right "<<right<<endl;
        for(I i=0;i<=end;i++){
            mpz_class d=hit-(1U<<i);bool ok=false;
            for(I p:ps)if(d%(p*p)==0){ok=true;break;}
            require(ok,"bad witness");
        }
    }
};
int main(int argc,char**argv){
    if(argc<3||argc>5)return 2;
    vector<I> fixed{0};
    for(int i=2;i<argc;i++)fixed.push_back(stoul(argv[i]));
    Search(stoul(argv[1]),fixed).run();
}
