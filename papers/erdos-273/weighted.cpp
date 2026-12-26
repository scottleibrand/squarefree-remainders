// Joint gap and assignment test. Compile this source alone.
#define main original_main
#include "check.cpp"
#undef main
#include <climits>


int cost[55441][6], budget, offset;
int fee(int m,int a) {
    int x=a+offset;
    return cost[m][3*(x%2)+(m%3?0:x%3)];
}

// Minimum price among phases whose gain falls at most slack short
// of the individual maximum. Unassigned phases are independent here.
struct Choice {
    int gain[6]={}, peak=0, m;
    bool present[6]={};
    Choice(const List& live,const Grid& w,int d,int p,int scale):m(p*d){
        int bins[720]; fill_n(bins,d,0);
        for(int x:live)bins[x%d]+=w[x];
        for(int a=0;a<d;++a){
            int x=a+offset,z=3*(x%2)+(m%3?0:x%3);
            present[z]=true;
            gain[z]=max(gain[z],scale*bins[a]);
            peak=max(peak,gain[z]);
        }
    }
    int least(int slack)const{
        int answer=INT_MAX;
        for(int z=0;z<6;z++)if(present[z] && peak-gain[z]<=slack)
            answer=min(answer,cost[m][z]);
        return answer;
    }
};
using Options=vector<Choice>;
bool project(const List& live,Grid& width,int i,int left,int remaining,
             const Options& fixedGrid,const List& future){
    ++splits;
    int low=left-future[i];
    Options vertical;
    vertical.reserve(cols.size());
    for(int d:cols){
        vertical.emplace_back(live,width,d,11,1);
        low-=vertical.back().peak;
    }
    int slack=target-1-low;
    if(slack<0)return true;
    int money=remaining;
    for(int j=i;j<int(fixedGrid.size());++j)money-=fixedGrid[j].least(slack);
    for(auto& c:vertical)money-=c.least(slack);
    if(money<0)return true;
    // For small slack, spend each missed hit just once. The best
    // cost for deficit at most b starts at zero for the empty list.
    if(slack<=250 && (i==int(rows.size()) || i==0 || i==4)){
        List dp(slack+1),next(slack+1);
        auto extend=[&](const Choice& c){
            fill(next.begin(),next.end(),INT_MAX);
            for(int z=0;z<6;z++)if(c.present[z]){
                int delta=c.peak-c.gain[z];
                for(int b=delta;b<=slack;b++)
                    next[b]=min(next[b],dp[b-delta]+cost[c.m][z]);
            }
            dp.swap(next);
        };
        for(int j=i;j<int(fixedGrid.size());++j)extend(fixedGrid[j]);
        for(auto& c:vertical)extend(c);
        if(dp[slack]>remaining)return true;
    }
    if(i==int(rows.size()))return false;
    int d=rows[i];
    vector<List> block(d);
    for(int x:live)if(width[x])block[x%d].push_back(x);
    for(int a=0;a<d;a++){
        int gain=11*int(block[a].size()),price=fee(7*d,a);
        if(fixedGrid[i].peak-gain>slack || price>remaining)continue;
        for(int x:block[a])--width[x];
        if(!project(live,width,i+1,left-gain,remaining-price,fixedGrid,future))return false;
        for(int x:block[a])++width[x];
    }
    return true;
}
bool baseSearch(int i,const List& live,int remaining){
    ++prefixes;
    int left=77*int(live.size()),low=left;
    for(int d:points)low-=best(live,ones,d,77);
    for(int d:rows)low-=11*best(live,ones,d,7);
    for(int d:cols)low-=7*best(live,ones,d,11);
    for(int j=i;j<int(common.size());j++)low-=77*best(live,ones,common[j],1);
    if(low>=target)return true;
    if(i==int(common.size())){
        Grid width; width.fill(7);
        Options options;
        List future(rows.size()+1);
        for(int d:rows)options.emplace_back(live,ones,d,7,11);
        for(int j=int(rows.size())-1;j>=0;j--)future[j]=future[j+1]+options[j].peak;
        for(int d:points){
            options.emplace_back(live,ones,d,77,1);
            left-=options.back().peak;
        }
        return project(live,width,0,left,remaining,options,future);
    }
    int d=common[i],omit=low+77*best(live,ones,d,1);
    for(int a=0;a<d;a++)if(canonical(i,a)&&fee(d,a)<=remaining){
        List next;
        for(int x:live)if(x%d!=a)next.push_back(x);
        if(omit-77*int(live.size()-next.size())>=target)continue;
        residue[d]=a;
        if(!baseSearch(i+1,next,remaining-fee(d,a)))return false;
    }
    return true;
}
int main(int argc,char**argv){
    check(argc==3);
    int id=stoi(argv[1]),s,m;
    ones.fill(1);
    run(id,true);
    int increase=stoi(argv[2]);
    check(increase>0 && increase<=250 && starts.count(id));
    target+=increase;
    while(cin>>s>>budget){
        int count=0,prev=18;
        while(cin>>m && m){
            check(m>prev && m<=55440 && 55440%m==0 && admissible(m));
            for(int z=0;z<6;z++){
                int f; check(bool(cin>>f)&&f>=0&&f<=10000000);
                if(s==id)cost[m][z]=f;
            }
            prev=m;
            ++count;
        }
        check(count==37 && cin.good());
        if(s==id)break;
    }
    check(cin.good()&&s==id&&budget>=0&&budget<=100000000);
    offset=1-residue[6];
    List live;
    for(int x=0;x<720;x++){
        bool ok=true;
        for(int j=0;j<6;j++)if(x%common[j]==residue[common[j]])ok=false;
        if(ok)live.push_back(x);
    }
    bool closed=baseSearch(6,live,budget);
    cout<<(closed?"PASS ":"OPEN ")<<id<<" lower "<<target<<" prefixes "<<prefixes<<" splits "<<splits<<endl;
    return closed?0:1;
}
