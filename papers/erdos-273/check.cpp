// Exhaustive lower-bound replay for the admissible divisors of 55,440.
// Uses integer weights on the remaining targets, not bit masks.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <map>
#include <string>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using List = vector<int>;
constexpr int period = 720;
using Grid = array<int, period>;
List common, rows, cols, points;
int target;
bool special, nontop;
int rowPrime, columnPrime;
// Within a surviving 720-fiber, each chosen row can delete one
// of rowPrime addresses. Allow a fresh address per hit until exhausted.
// Each column can then hit at most the sum of remaining widths
// in one projected residue. Point hits are always charged in full.
long long prefixes, splits;
int residue[721];
bool admissible(int m) {
    if (m < 4) return false;
    for (int j=2; j*j<=m+1; ++j) if ((m+1)%j==0) return false;
    return true;
}
bool allowed(int m,int a) {
    if (!special) return true;
    if (m==40 && a%8==2) return false;
    return a%2==0 || (m!=22 && m!=28 && m!=30 && m!=40 && m!=42 && m!=60);
}
// For the next common modulus, two residues are equivalent if their
// agreement with every fixed class at every parity-relative prime level
// is identical. Generate the least unused child within each parent.
bool canonical(int i,int a) {
    for(int p : {5,3,2}) {
        for(int h=2*p; common[i]%h==0; h*=p) {
            int u=h/p;
            int used=0;
            for(int j=0;j<i;++j) {
                int d=common[j];
                if(d%h==0 && residue[d]%u==a%u)
                    used |= 1<<((residue[d]/u)%p);
            }
            int mask=1<<((a/u)%p);
            if(!(used&mask) && (used&(mask-1))!=mask-1) return false;
        }
    }
    return true;
}
int best(const List& free, const Grid& weight,int d,int multiplier) {
    int bins[720]; fill_n(bins,d,0);
    for(int x:free) bins[x%d]+=weight[x];
    int ans=0;
    for(int a=0;a<d;++a) if(allowed(multiplier*d,a)) ans=max(ans,bins[a]);
    return ans;
}
Grid ones;
void verifyRows(const List& free,Grid& width,int i,int left,const List& future) {
    ++splits;
    // Future row gains cannot increase. Column gains also cannot
    // increase as more rows consume width. If the relaxation could
    // improve the supplied witness at a leaf, fail loudly.
    int bound=left-future[i];
    for(int d:cols) bound-=best(free,width,d,columnPrime);
    if(bound>=target) return;
    if(i==int(rows.size())) {
        cerr<<"Unclosed projection at "<<left<<" lower "<<bound<<" target "<<target<<'\n';
        exit(1);
    }
    int d=rows[i];
    vector<List> block(d);
    for(int x:free) if(width[x]>0)block[x%d].push_back(x);
    for(int a=0;a<d;++a) if(allowed(rowPrime*d,a)) {
        // Replace this one optimistic row credit by its actual value.
        if(bound+future[i]-future[i+1]-columnPrime*int(block[a].size())>=target) continue;
        for(int x:block[a])--width[x];
        verifyRows(free,width,i+1,left-columnPrime*int(block[a].size()),future);
        for(int x:block[a])++width[x];
    }
}
void visit(int i,const List& free) {
    // A separate search for the first six outside the 427 graph.
    if(i==6 && nontop){
        int a[]={0,1,0,3,2,5};
        bool same=true;
        for(int k=0;k<6;k++)for(int j=0;j<k;j++){
            int g=gcd(common[k],common[j]);
            if(((residue[common[k]]-residue[common[j]])%g==0)!=((a[k]-a[j])%g==0))same=false;
        }
        if(same)return;
    }
    ++prefixes;
    int left=77*int(free.size());
    for(int d:points) left-=best(free,ones,d,77);
    List future(rows.size()+1);
    for(int j=int(rows.size())-1;j>=0;--j)
        future[j]=future[j+1]+columnPrime*best(free,ones,rows[j],rowPrime);
    int low=left-future.front();
    for(int d:cols) low-=rowPrime*best(free,ones,d,columnPrime);
    for(int j=i;j<int(common.size());++j) low-=77*best(free,ones,common[j],1);
    if(low>=target) return;
    if(i==int(common.size())){
        Grid width; width.fill(rowPrime);
        verifyRows(free,width,0,left,future);
        return;
    }
    int d=common[i];
    int omit=low+77*best(free,ones,d,1);
    for(int a=0;a<d;a++) if(allowed(d,a)&&canonical(i,a)) {
        List next;
        for(int x:free) if(x%d!=a) next.push_back(x);
        if(omit-77*int(free.size()-next.size())>=target)continue;
        residue[d]=a;
        visit(i+1,next);
    }
}

// The 43 witness residues are in increasing order of actual modulus.
// Keys 0, 6 and 35 denote additional restrictions within translated 339.
struct Record { int gaps; List phases; };
const map<int,Record> records{
{339, {8885, {0, 0, 1, 2, 1, 4, 1, 3, 13, 10, 5, 5, 7, 3, 9, 34, 11, 25, 41, 55, 21, 19, 37, 29, 63, 71, 39, 139, 75, 235, 469, 123, 77, 93, 70, 213, 183, 430, 147, 603, 1203, 2163, 6483}}},
{356, {8971, {0, 0, 1, 2, 1, 1, 1, 3, 3, 22, 5, 5, 15, 5, 9, 10, 3, 25, 13, 70, 7, 69, 117, 29, 27, 71, 34, 39, 35, 99, 189, 87, 77, 97, 46, 147, 159, 406, 11, 83, 263, 729, 1447}}},
{365, {8995, {0, 1, 0, 3, 1, 3, 0, 2, 11, 9, 2, 5, 54, 5, 8, 69, 6, 14, 17, 23, 11, 77, 66, 18, 35, 53, 47, 138, 41, 38, 107, 14, 86, 95, 105, 26, 65, 378, 197, 74, 125, 245, 1445}}},
{366, {9333, {0, 1, 1, 3, 1, 0, 0, 2, 23, 6, 5, 4, 35, 2, 9, 66, 6, 6, 22, 167, 20, 29, 57, 69, 17, 10, 38, 59, 8, 14, 119, 62, 25, 107, 154, 77, 89, 389, 50, 122, 362, 1202, 1442}}},
{371, {9349, {0, 1, 0, 3, 1, 0, 1, 2, 11, 21, 2, 5, 14, 5, 8, 45, 6, 14, 11, 6, 41, 17, 34, 18, 35, 46, 33, 38, 77, 54, 107, 26, 22, 95, 9, 146, 65, 418, 197, 83, 125, 245, 725}}},
{375, {9290, {0, 1, 0, 3, 3, 5, 1, 2, 12, 21, 34, 5, 2, 5, 8, 9, 6, 14, 17, 141, 11, 38, 66, 18, 35, 46, 29, 138, 41, 62, 107, 26, 86, 101, 45, 146, 65, 378, 70, 258, 246, 486, 726}}},
{376, {8751, {0, 1, 0, 3, 2, 0, 1, 2, 11, 21, 22, 5, 23, 5, 7, 9, 6, 10, 11, 33, 41, 17, 134, 38, 35, 106, 33, 197, 83, 14, 107, 65, 86, 95, 45, 46, 125, 398, 1301, 185, 245, 1205, 1445}}},
{381, {9055, {0, 1, 0, 2, 1, 3, 1, 2, 11, 27, 2, 5, 54, 5, 7, 45, 6, 14, 15, 126, 15, 17, 34, 18, 35, 46, 51, 78, 11, 38, 107, 83, 22, 95, 9, 125, 65, 378, 53, 258, 245, 725, 2165}}},
{382, {8690, {0, 1, 0, 2, 2, 3, 1, 3, 11, 9, 22, 5, 54, 5, 13, 27, 7, 10, 15, 126, 15, 77, 166, 38, 35, 58, 33, 17, 11, 39, 107, 65, 38, 185, 51, 94, 125, 6, 389, 245, 605, 965, 1445}}},
{387, {7972, {0, 1, 0, 3, 2, 3, 1, 2, 11, 9, 22, 5, 23, 5, 8, 33, 6, 10, 17, 5, 11, 29, 54, 38, 17, 154, 29, 35, 53, 46, 125, 197, 86, 47, 69, 126, 107, 14, 202, 317, 246, 486, 726}}},
{389, {8532, {0, 1, 1, 2, 2, 0, 1, 3, 3, 6, 25, 5, 57, 5, 9, 30, 13, 10, 11, 75, 41, 39, 70, 49, 17, 58, 10, 99, 29, 35, 279, 27, 165, 107, 202, 22, 159, 94, 106, 129, 125, 245, 725}}},
{390, {8833, {0, 1, 1, 2, 1, 0, 1, 3, 3, 6, 5, 5, 10, 5, 7, 66, 6, 51, 11, 22, 41, 27, 34, 127, 9, 10, 10, 58, 83, 43, 117, 46, 169, 99, 30, 166, 39, 418, 251, 15, 135, 249, 729}}},
{395, {8422, {0, 1, 1, 3, 2, 0, 0, 2, 23, 21, 30, 5, 5, 5, 9, 9, 6, 10, 11, 33, 23, 29, 35, 22, 17, 106, 33, 209, 59, 38, 119, 77, 86, 107, 154, 14, 167, 45, 202, 197, 134, 250, 1446}}},
{401, {7967, {0, 1, 1, 3, 2, 3, 0, 2, 23, 9, 30, 5, 5, 5, 9, 33, 6, 10, 17, 95, 11, 29, 102, 14, 17, 106, 2, 209, 35, 54, 59, 197, 86, 47, 154, 126, 107, 69, 202, 317, 246, 486, 2166}}},
{405, {8624, {0, 1, 0, 3, 1, 5, 0, 2, 11, 21, 2, 5, 54, 5, 8, 45, 6, 14, 17, 33, 11, 77, 66, 18, 35, 46, 47, 138, 41, 38, 107, 14, 86, 29, 9, 26, 65, 69, 62, 74, 246, 486, 1446}}},
{407, {8611, {0, 1, 1, 2, 1, 3, 1, 2, 23, 18, 5, 4, 35, 3, 9, 42, 6, 6, 15, 30, 9, 29, 185, 126, 17, 10, 27, 70, 40, 22, 119, 47, 7, 107, 442, 167, 77, 370, 250, 670, 1090, 1930, 726}}},
{423, {8004, {0, 1, 1, 2, 2, 3, 1, 2, 23, 9, 30, 5, 5, 5, 9, 27, 6, 10, 15, 15, 15, 29, 102, 14, 17, 106, 33, 209, 53, 46, 119, 77, 86, 107, 154, 126, 167, 22, 202, 197, 246, 486, 726}}},
{427, {7804, {0, 1, 0, 3, 2, 5, 1, 2, 11, 21, 22, 5, 54, 5, 8, 9, 6, 10, 17, 33, 11, 77, 6, 38, 35, 154, 33, 18, 41, 54, 107, 14, 46, 29, 45, 134, 65, 398, 202, 74, 374, 494, 734}}},
{429, {7959, {0, 1, 1, 3, 2, 5, 0, 2, 3, 11, 30, 8, 45, 5, 4, 65, 6, 10, 17, 57, 17, 9, 102, 14, 35, 106, 53, 69, 23, 54, 53, 9, 86, 107, 154, 126, 39, 117, 202, 129, 246, 486, 2166}}},
{0, {9168, {1, 1, 0, 3, 2, 5, 0, 0, 2, 11, 14, 4, 44, 6, 8, 0, 4, 10, 40, 71, 24, 68, 86, 38, 36, 58, 35, 64, 34, 108, 188, 56, 126, 96, 154, 246, 128, 368, 52, 184, 244, 1444, 3604}}},
{6, {9236, {1, 1, 0, 3, 2, 5, 0, 0, 2, 11, 14, 6, 44, 4, 8, 6, 8, 10, 18, 71, 40, 68, 86, 108, 16, 12, 35, 128, 34, 24, 188, 64, 46, 106, 156, 142, 158, 372, 192, 124, 244, 1444, 2164}}},
{35, {8885, {1, 1, 0, 3, 2, 5, 0, 0, 12, 11, 14, 4, 24, 2, 8, 35, 8, 10, 40, 36, 20, 18, 6, 38, 32, 52, 80, 64, 188, 104, 198, 92, 126, 182, 71, 62, 302, 431, 100, 244, 604, 1444, 3604}}},
};
const map<int,List> starts{
{356,{0,0,1,2,1,1}},
{339,{0,0,1,2,1,4}},
{390,{0,1,1,2,1,0}},
{381,{0,1,0,2,1,3}},
{407,{0,1,1,2,1,3}},
{389,{0,1,1,2,2,0}},
{382,{0,1,0,2,2,3}},
{423,{0,1,1,2,2,3}},
{371,{0,1,0,3,1,0}},
{366,{0,1,1,3,1,0}},
{365,{0,1,0,3,1,3}},
{405,{0,1,0,3,1,5}},
{376,{0,1,0,3,2,0}},
{395,{0,1,1,3,2,0}},
{387,{0,1,0,3,2,3}},
{401,{0,1,1,3,2,3}},
{427,{0,1,0,3,2,5}},
{429,{0,1,1,3,2,5}},
{375,{0,1,0,3,3,5}},

};
void check(bool ok) {
    if(!ok){cerr<<"Certificate mismatch\n";exit(1);}
}
void run(int id,bool quick) {
    special=(id==0 || id==6 || id==35);
    nontop=(id==-2);
    const Record& rec=records.at(id==-1?427:nontop?429:id);
    target=rec.gaps;
    common.clear(); rows.clear(); cols.clear(); points.clear();
    for(int d=1;d<=period;d++)if(period%d==0){
        if(admissible(d))common.push_back(d);
        if(admissible(7*d))rows.push_back(d);
        if(admissible(11*d))cols.push_back(d);
        if(admissible(77*d))points.push_back(d);
    }
    check(common.size()==13 && rows.size()==12 && cols.size()==10 && points.size()==8);
    rowPrime=7; columnPrime=11;
    // Traverse the other direction for these prescribed starting phases.
    if(special){swap(rows,cols); swap(rowPrime,columnPrime);}
    if(special)common={4,6,10,12,16,18,36,72,30,40,60,180,240};
    List fixed=id<0 ? List{0} : special ? List{1,1,0,3,2,5,11,id} : starts.at(id);
    int n=fixed.size();
    for(int j=0;j<n;j++)residue[common[j]]=fixed[j];
    // Independent attainment check. Directly mark actual integers.
    vector<int> covered(55440);
    map<int,int> at;
    for(int m=4;m<=55440;++m) if(55440%m==0 && admissible(m)) {
        int a=rec.phases.at(at.size());
        check(0<=a && a<m && allowed(m,a));
        at[m]=a;
        for(int x=a;x<55440;x+=m)++covered[x];
    }
    check(at.size()==43 && rec.phases.size()==43);
    check(count(covered.begin(),covered.end(),0)==target);
    for(int i=0;i<n;i++)check(at.at(common[i])==fixed[i]);
    int singles=0;
    for(int x=0;x<720;++x) {
        int k=0;
        for(int d : {4,6,10,12,16,18}) k+=(x%d==at.at(d));
        singles+=(k==1);
    }
    check(singles==(special?339:id==-1?427:nontop?429:id));
    if(nontop)check(at.at(4)%2!=at.at(10)%2);
    if(!quick){
        List free;
        for(int x=0;x<period;x++){
            bool keep=true;
            for(int j=0;j<n;j++)if(x%common[j]==fixed[j])keep=false;
            if(keep)free.push_back(x);
        }
        prefixes=splits=0;
        visit(n,free);
    }
    cout<<(quick?"WITNESS ":"PASS ")<<id<<" gaps "<<target;
    if(!quick)cout<<" prefixes "<<prefixes<<" splits "<<splits;
    cout<<endl;
}
int main(int argc,char**argv) {
    ones.fill(1);
    check(records.size()==22 && starts.size()==19);
    if(argc==2 && string(argv[1])!="--witnesses"){
        run(stoi(argv[1]),false);
        return 0;
    }
    check(argc<=2);
    for(int id : {-1,-2})run(id,argc==2);
    for(auto& entry:records)run(entry.first,argc==2);
}
