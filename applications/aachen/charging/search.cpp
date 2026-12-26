// Deterministic witness generator for the bundled Aachen instances.
// A failed run says nothing about feasibility. See check.py for the proofs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;

using Cost = int64_t;
struct Bus {
    int ready, full, id;
    bool operator<(const Bus& b) const {
        return tie(ready,full) < tie(b.ready,b.full);
    }
};
using State = array<Bus,32>;
struct Move {
    Cost score;
    int parent, bus;
    bool operator<(const Move& m) const {
        return tie(score,parent,bus) < tie(m.score,m.parent,m.bus);
    }
};
struct Need {
    int ready, full, count;
};

int main(int argc, char** argv) {
    if (argc != 13) throw invalid_argument("Use build.py to supply the search recipe.");
    const int k=stoi(argv[1]), width=stoi(argv[2]), range=stoi(argv[3]);
    mt19937 rng(stoul(argv[4]));
    const int noise=stoi(argv[5]), shape=stoi(argv[6]), gap=stoi(argv[7]), reserve=stoi(argv[8]);
    const int start=stoi(argv[9]), stop=stoi(argv[10]), weight=stoi(argv[11]), pressure=stoi(argv[12]);
    if (k<1 || k>32 || width<=0 || width>32768 || noise<0 || noise>1000000 ||
        abs(shape)>100 || weight<0 || weight>100000 || pressure<0 || pressure>1000000 ||
        (range!=180 && range!=420) || gap<0 || gap>5 || reserve<0 || reserve>5)
        throw invalid_argument("Unexpected recipe.");
    const int D=range/gcd(range,180), H=180/gcd(range,180);
    int n;
    if (!(cin>>n) || n<1 || n>400) throw invalid_argument("Unexpected input size.");
    vector<int> s(n+1), d(n);
    for (int i=0; i<n; ++i) {
        if (!(cin>>s[i]>>d[i]) || s[i]<0 || s[i]>2000 || d[i]<1 || d[i]>130)
            throw invalid_argument("Trip outside benchmark domain.");
    }
    s[n]=s[n-1]+1;
    vector<int> earliest=s;
    for (int i=n-1; i>=0; --i) earliest[i]=min(s[i],earliest[i+1]);

    // Optional exact pricing of each single bus on a chronological suffix.
    // A state with f <= D*s[i] has no debt left at departure i.
    const bool priced=weight>0;
    if ((priced || pressure) && !is_sorted(s.begin(),s.end()))
        throw invalid_argument("Lookahead requires chronological order.");
    vector<int> next(2200,n), remaining(n+1);
    vector<vector<int>> best(n+1,vector<int>(D*310+1));
    auto value=[&](int i, int ready, int full) {
        if (!priced) return 0;
        int j=max(i,next.at(ready));
        return best.at(j).at(max(0,full-D*s[j]));
    };
    if (priced) {
        for (int t=0; t<(int)next.size(); ++t)
            next[t]=lower_bound(s.begin(),s.begin()+n,t)-s.begin();
        for (int i=n-1; i>=0; --i) {
            int price=max(0,min({(D+H)*d[i],D*(s[i]-start)+(D+H)*d[i],
                D*(stop-s[i])-H*(range-d[i]),D*(stop-start)}));
            remaining[i]=remaining[i+1]+price;
            for (int debt=0; debt<(int)best[i].size(); ++debt) {
                int f=D*s[i]+debt;
                int mx=value(i+1,0,f);
                if (debt+H*(d[i]+reserve)<=range*H)
                    mx=max(mx,price+value(i+1,s[i]+d[i]+gap,f+(D+H)*d[i]));
                best[i][debt]=mx;
            }
        }
    }

    vector<State> cur(1);
    for (int j=0; j<k; ++j) cur[0][j]={0,0,j};
    vector<vector<pair<int,int>>> history;
    for (int i=0; i<n; ++i) {
        vector<Move> moves;
        // Jobs in each future simultaneous set need distinct buses. Count
        // those with earlier or equal latest virtual start than its pivot.
        vector<Need> needs;
        if (pressure) {
            for (int j=i+1; j<n && s[j]<s[i]+140; ++j) {
                int launch=D*s[j]+H*(range-d[j]), required=0;
                for (int l=i+1; l<=j; ++l)
                    required += s[l]+d[l]>s[j] && D*s[l]+H*(range-d[l])<=launch;
                needs.push_back({s[j],launch,required});
            }
        }
        auto term=[&](int e,int f) {
            int debt=max(0,f-D*earliest[i+1]);
            return (1000LL*debt+Cost(shape)*debt*debt/D-Cost(weight)*value(i+1,e,f))/D;
        };
        const int finish=s[i]+d[i]+gap, duration=(D+H)*d[i];
        for (int j=0; j<(int)cur.size(); ++j) {
            const auto& b=cur[j];
            Cost score=0;
            int possible=0;
            for (int l=0; l<k; ++l) {
                score+=term(b[l].ready,b[l].full);
                possible+=value(i+1,b[l].ready,b[l].full);
            }
            bool bad[32]={}, viable=true;
            Cost penalty[32]={};
            for (auto [e,g,required]:needs) {
                int slack=-required;
                for (int l=0; l<k; ++l) slack += b[l].ready<=e && b[l].full<=g;
                if (slack<0) { viable=false; break; }
                if (slack>4) continue;
                score+=pressure/(1+slack*slack);
                for (int l=0; l<k && b[l].ready<=s[i]; ++l) {
                    if (b[l].full>g) continue;
                    if (finish<=e && max(b[l].full,D*s[i])+duration<=g) continue;
                    if (!slack) bad[l]=true;
                    else penalty[l]+=pressure/(1+(slack-1)*(slack-1))-pressure/(1+slack*slack);
                }
            }
            if (!viable) continue;
            for (int l=0; l<k && b[l].ready<=s[i]; ++l) {
                if (bad[l]) continue;
                int f=max(b[l].full,D*s[i]);
                bool same=false;
                for (int u=0; u<l; ++u) same |= f==max(b[u].full,D*s[i]);
                if (same || f+(d[i]+reserve)*H>D*s[i]+range*H) continue;
                int available=possible-value(i+1,b[l].ready,b[l].full)+value(i+1,finish,f+duration);
                if (available<remaining[i+1]) continue;
                auto nextScore=score+penalty[l]-term(b[l].ready,b[l].full)+term(finish,f+duration);
                moves.push_back({nextScore+int(rng()%(1+noise)),j,l});
            }
        }
        if (moves.empty()) {
            cerr << "Beam exhausted at job " << i << ".\n";
            return 2;
        }
        int limit=min((int)moves.size(),2*width);
        partial_sort(moves.begin(),moves.begin()+limit,moves.end());
        vector<State> keep;
        vector<pair<int,int>> parents;
        vector<int> slots(width*16,-1);
        for (int j=0; j<limit && (int)keep.size()<width; ++j) {
            auto m=moves[j];
            auto state=cur[m.parent];
            int id=state[m.bus].id;
            state[m.bus].ready=finish;
            state[m.bus].full=max(D*s[i],state[m.bus].full)+duration;
            for (int l=0; l<k; ++l) {
                if (state[l].ready<=earliest[i+1]) state[l].ready=0;
                state[l].full=max(state[l].full,D*earliest[i+1]);
            }
            stable_sort(state.begin(),state.begin()+k);
            // Deduplicate interchangeable buses without comparing their IDs.
            uint64_t h=1;
            for (int l=0;l<k;++l) h=h*999983u+state[l].ready*4000+state[l].full;
            size_t slot=h%slots.size();
            auto same=[](Bus x, Bus y) { return x.ready==y.ready && x.full==y.full; };
            while (slots[slot]>=0 &&
                    !equal(state.begin(),state.begin()+k,keep[slots[slot]].begin(),same))
                slot=(slot+1)%slots.size();
            if (slots[slot]>=0) continue;
            slots[slot]=keep.size();
            keep.push_back(state);
            parents.emplace_back(m.parent,id);
        }
        history.push_back(move(parents));
        cur.swap(keep);
    }
    vector<int> assignment(n);
    for (int i=n-1,j=0; i>=0; --i) {
        auto [parent,bus]=history[i][j];
        assignment[i]=bus;
        j=parent;
    }
    for (int id:assignment) cout<<id<<' ';
    cout<<'\n';
}
