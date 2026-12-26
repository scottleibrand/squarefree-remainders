// Prefix lower bounds for survivors after every 11-smooth modulus, all 19 starts.
#define GRID_LIBRARY
#include "fibers.cpp"
#include <fstream>
#include <map>
using I=long long;
constexpr I S=1000000000000LL;
struct Escape : Problem {
 I tail,weight[N+1]{},best[2]={S,S};
 vector<pair<int,int>> other;
 int minimum[2]={};
 void descend(int i,const V& live){
   ++visited;
   int mx[N+1]={};
   for(int d=1;d<=N;d++)if(N%d==0)mx[d]=maximum(live,d,1);
   I price=tail;
   for(int d=1;d<=N;d++)price+=weight[d]*mx[d];
   int low=int(live.size())*77;
   for(auto [d,u]:other)low-=u*mx[d];
   for(int j=i;j<int(base.size());j++)low-=77*mx[base[j]];
   bool done=true;
   for(int k=0;k<2;k++){
     I bound=S*max(minimum[k],low)/55440-price;
     if(i==int(base.size()))best[k]=min(best[k],bound);
     if(bound<best[k])done=false;
   }
   if(done)return;
   int m=base[i];
   set<array<int,14>> seen;
   vector<pair<int,int>> order;
   for(int a=0;a<m;a++)if(seen.insert(signature(i,a)).second){
      int hits=0;for(int x:live)if(x%m==a)++hits;
      order.emplace_back(-hits,a);
   }
   sort(order.begin(),order.end());
   for(auto [neg,a]:order){
     phase[m]=a;V next;
     for(int x:live)if(x%m!=a)next.push_back(x);
     descend(i+1,next);
   }
 }
};
int main(int argc,char**argv){
 assert(argc==3||argc==4);
 int id,floor; Six s{};
 map<int,int> extra={{356,20},{365,24},{371,stoi(argv[2])},{381,6},{382,2},{390,12},{405,3}};
 assert(extra[371]>=72&&extra[371]<=250);
 while(cin>>id>>floor){
 for(int &x:s)cin>>x;
 assert(cin);
 if(id<339)continue;
 Escape e{};
 e.minimum[0]=floor;
 e.minimum[1]=floor+extra[id];
 ifstream file(argv[1]);
 file>>e.tail; int d;
 while(file>>d){assert(1<=d&&d<=720&&720%d==0);file>>e.weight[d];}
 assert(file.eof()&&e.tail>0&&e.weight[2]);
 for(int m=4;m<=720;m+=2)if(720%m==0&&admiss(m))e.base.push_back(m);
 assert(e.base.size()==13);
 if(argc==4)swap(e.base[6],e.base[7]);
 V live;
 for(int x=0;x<N;x++){
    bool ok=true;
    for(int j=0;j<6;j++){
       int m=e.base[j];e.phase[m]=s[j];
       if(x%m==s[j])ok=false;
    }
    if(ok)live.push_back(x);
 }
 for(int m=4;m<=55440;m+=2)if(55440%m==0&&admiss(m)&&720%m){int t=gcd(m,77);e.other.emplace_back(m/t,77/t);}
 e.descend(6,live);
 cout<<id<<" "<<e.minimum[0]<<" "<<e.best[0]<<" "<<e.minimum[1]<<" "<<e.best[1]<<endl;
 }
}
