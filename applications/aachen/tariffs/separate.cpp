// Floating-point separation oracle for discovery. The exact checker uses
// a different skip/take recurrence, implemented in Python.
#include <algorithm>
#include <cmath>
#include <vector>
using namespace std;

namespace {
constexpr int Full = 1260;
constexpr int States = Full + 1;

struct Table {
    vector<double> value;
    vector<int> who;
    explicit Table(int n) : value(States * n), who(States * n, -1) {}
};
}

extern "C" double optimize(int n, const int *s, const int *d, const double *w,
                           int *sol, double *maxval, int ties) {
    vector<int> times;
    for (int i = 0; i < n; ++i) {
        times.push_back(s[i]);
        times.push_back(s[i] + d[i]);
    }
    sort(times.begin(), times.end());
    times.erase(unique(times.begin(), times.end()), times.end());
    int count = times.size();
    vector<int> a(n), b(n);
    vector<vector<int>> start(count), finish(count);
    for (int i = 0; i < n; ++i) {
        a[i] = lower_bound(times.begin(), times.end(), s[i]) - times.begin();
        b[i] = lower_bound(times.begin(), times.end(), s[i]+d[i]) - times.begin();
        start[a[i]].push_back(i);
        finish[b[i]].push_back(i);
    }
    // Forward value at level c is the best prefix with at least c energy
    // remaining. Reverse value is the best suffix given Full minus c initial energy.
    auto pass = [&](bool back) {
        Table dp(count);
        const auto &arcs = back ? start : finish;
        const auto &from = back ? b : a;
        int inc = back ? -1 : 1;
        for (int step = 1; step < count; ++step) {
            int j = back ? count - 1 - step : step, k = j - inc;
            int gain = min(Full, abs(times[j] - times[k]) * 7);
            double *dst = &dp.value[States * j];
            const double *src = &dp.value[States * k];
            fill(dst, dst + gain, src[0]);
            copy(src, src + States - gain, dst + gain);
            for (int i : arcs[j]) {
                int cost = d[i] * 3;
                int *who = &dp.who[States * j];
                const double *base = &dp.value[States * from[i] + cost];
                for (int c = 0; c < States - cost; ++c) {
                    double candidate = base[c] + w[i];
                    if (candidate > dst[c] + 1e-10 ||
                        ((ties & 1) && candidate >= dst[c] - 1e-10)) {
                        dst[c] = candidate;
                        who[c] = i;
                    }
                }
            }
        }
        return dp;
    };
    auto f = pass(false), r = pass(true);
    // One most valuable feasible column through each possible forced trip.
    for (int i = 0; i < n; ++i) {
        double best = -1e12;
        int split = 0, cost = 3 * d[i];
        int *row = &sol[i * n];
        fill(row, row + n, 0);
        row[i] = 1;
        for (int c = 0; c <= Full - cost; ++c) {
            double y = f.value[a[i] * States + Full - c]
                     + r.value[b[i] * States + c + cost];
            if (y > best || ((ties & 2) && y >= best)) {
                best = y;
                split = c;
            }
        }
        maxval[i] = best + w[i];
        for (int back = 0; back < 2; ++back) {
            int j = back ? b[i] : a[i];
            int c = back ? split + cost : Full - split;
            const auto &dir = back ? r : f;
            while (j != (back ? count - 1 : 0)) {
                int k = dir.who[j * States + c];
                if (k < 0) {
                    int next = j + (back ? 1 : -1);
                    c = max(0, c - 7 * abs(times[j] - times[next]));
                    j = next;
                } else {
                    row[k] = 1;
                    c += 3 * d[k];
                    j = back ? b[k] : a[k];
                }
            }
        }
    }
    return f.value[(count - 1) * States];
}
