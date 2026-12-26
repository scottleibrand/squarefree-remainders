// Heuristic search only. The Python checkers perform all certification.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <random>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

struct Node {
    int job, skip, take;
};
constexpr int Buses = 21;
constexpr int Words = 6;  // Covers both input sizes. The driver checks this.

// Nodes are in postorder. Node 0 represents the single empty suffix.
// For a log weight w_i added when job i is taken, compute log Z for each
// node and use reverse differentiation to accumulate Buses * E[incidence].
extern "C" double partition(int size, const Node *nodes, const double *w,
                            double *gradient, double *logZ) {
    vector<double> flow(size), prob(size);
    logZ[0] = 0;
    for (int k = 1; k < size; ++k) {
        auto [j, a, b] = nodes[k];
        double yes = logZ[b] + w[j];
        if (a < 0) {
            logZ[k] = yes;
            prob[k] = 1;
        } else {
            double no = logZ[a];
            logZ[k] = max(no, yes) + log1p(exp(-abs(no - yes)));
            prob[k] = exp(yes - logZ[k]);
        }
    }
    flow.back() = Buses;
    for (int k = size - 1; k > 0; --k) {
        auto [j, a, b] = nodes[k];
        double x = flow[k] * prob[k];
        gradient[j] += x;
        flow[b] += x;
        if (a >= 0) flow[a] += flow[k] - x;
    }
    return Buses * logZ[size - 1];
}

using Fleet = array<int, Buses>;
using Mask = array<uint64_t, Words>;

struct Hash {
    size_t operator()(const Fleet &fleet) const {
        uint64_t key = 1;
        for (int v : fleet) key = key * 999983u + v;
        return key;
    }
};

struct State {
    Fleet v, id;
    // Keep bus identities for reconstructing duties, but deduplicate by node
    // multiset alone. Interchangeable suffixes can be swapped freely.
    void canonicalize() {
        for (int k = 1; k < Buses; ++k) {
            if (v[k - 1] <= v[k]) continue;
            int l = v[k], r = id[k], a = k;
            while (a && v[a - 1] > l) {
                v[a] = v[a - 1];
                id[a] = id[a - 1];
                --a;
            }
            v[a] = l;
            id[a] = r;
        }
    }
};

struct Choice {
    double score;
    int parent, which;
    bool operator<(Choice c) const {
        if (score != c.score) return score > c.score;
        if (parent != c.parent) return parent < c.parent;
        return which < c.which;
    }
};

// At a layer each bus reaches a node whose next job is either i or later.
// To serve i take one outgoing arc and skip i on every other bus.
extern "C" int search(int n, int size, const Node *nodes, const double *z,
                      const double *weights, double futurePenalty,
                      int width, int seed, double noise, int *result) {
    if (n > Words * 64 || width <= 0) return -1;
    vector<Mask> can(size), must(size);
    for (int k = 1; k < size; ++k) {
        auto [j, a, b] = nodes[k];
        can[k] = can[b];
        must[k] = must[b];
        can[k][j / 64] |= 1ULL << (j % 64);
        must[k][j / 64] |= 1ULL << (j % 64);
        if (a >= 0) {
            for (int q = 0; q < Words; ++q) {
                can[k][q] |= can[a][q];
                must[k][q] &= must[a][q];
            }
        }
    }

    // Optional one-service pressure. Under the route distribution implied
    // by the fitted weights, estimate the sum of service probabilities and
    // its variance for each job in the next 48 layers.
    constexpr int Horizon = 48;
    using Block = array<float, Horizon>;
    vector<Block> expected, squared;
    if (futurePenalty) {
        expected.resize(size);
        squared.resize(size);
        for (int l = 1; l < size; ++l) {
            auto [j, a, b] = nodes[l];
            double u = exp(z[b] + weights[j] - z[l]);
            for (int k = 0; k < Horizon; ++k) {
                int x = j + k - nodes[b].job;
                int y = a < 0 ? -1 : j + k - nodes[a].job;
                double p = (k == 0 ? u : 0)
                    + (x >= 0 ? u * expected[b][x] : 0)
                    + (y >= 0 ? (1 - u) * expected[a][y] : 0);
                expected[l][k] = p;
                squared[l][k] = p * p;
            }
        }
    }
    mt19937 rng(seed);
    uniform_real_distribution<double> jitter(0, noise);
    vector<State> cur(1);
    for (int k = 0; k < Buses; ++k) {
        cur[0].v[k] = size - 1;
        cur[0].id[k] = k;
    }
    vector<vector<pair<int,int>>> history;
    Mask remaining{};
    for (int j = 0; j < n; ++j)
        remaining[j / 64] |= 1ULL << (j % 64);
    for (int i = 0; i < n; ++i) {
        remaining[i / 64] &= ~(1ULL << (i % 64));
        vector<Choice> choices;
        for (int p = 0; p < (int)cur.size(); ++p) {
            const auto &v = cur[p].v;
            double score = 0;
            int forced = -1;
            for (int k = 0; k < Buses; ++k) {
                int l = v[k], a = nodes[l].job == i ? nodes[l].skip : l;
                if (a < 0) {
                    if (forced >= 0) {
                        forced = Buses;
                        break;
                    }
                    forced = k;
                } else {
                    score += z[a];
                }
            }
            if (forced == Buses) continue;
            Block mass{}, sumSq{};
            auto update = [&](Block &x, Block &sq, int l, int sign) {
                if (l <= 0) return;
                int offset = nodes[l].job - i - 1;
                for (int h = offset; h < Horizon; ++h) {
                    x[h] += sign * expected[l][h - offset];
                    sq[h] += sign * squared[l][h - offset];
                }
            };
            if (futurePenalty) {
                for (int l : v) {
                    update(mass, sumSq, nodes[l].job == i ? nodes[l].skip : l, 1);
                }
            }
            for (int k = 0; k < Buses; ++k) {
                int l = v[k];
                if (nodes[l].job != i || (forced >= 0 && k != forced)) continue;
                if (k && v[k - 1] == l) continue;
                auto [j, a, b] = nodes[l];
                double gain = z[b] - (a >= 0 ? z[a] : 0) + jitter(rng);
                float loss = 0;
                if (futurePenalty) {
                    Block x = mass, sq = sumSq;
                    update(x, sq, a, -1);
                    update(x, sq, b, 1);
                    for (int h = 0; h < min(Horizon, n - i - 1); ++h) {
                        float deviation = x[h] - 1;
                        loss += deviation * deviation / (0.1f + x[h] - sq[h]);
                    }
                }
                choices.push_back({score + gain - futurePenalty * loss, p, k});
            }
        }
        sort(choices.begin(), choices.end());
        vector<State> next;
        next.reserve(width);
        vector<pair<int,int>> parents;
        unordered_set<Fleet, Hash> seen;
        for (auto ch : choices) {
            State y = cur[ch.parent];
            int bus = y.id[ch.which];
            Mask covered{}, required{};
            bool bad = false;
            for (int k = 0; k < Buses; ++k) {
                int l = y.v[k];
                if (nodes[l].job == i) {
                    l = k == ch.which ? nodes[l].take : nodes[l].skip;
                    y.v[k] = l;
                }
                for (int q = i / 64; q < Words; ++q) {
                    covered[q] |= can[l][q];
                    bad |= (required[q] & must[l][q]) != 0;
                    required[q] |= must[l][q];
                }
                if (bad) break;
            }
            if (bad || remaining != covered) continue;
            y.canonicalize();
            if (!seen.insert(y.v).second) continue;
            next.push_back(y);
            parents.emplace_back(ch.parent, bus);
            if ((int)next.size() == width) break;
        }
        if (next.empty()) return i;
        history.push_back(move(parents));
        cur.swap(next);
    }
    int p = 0;
    for (int j = n - 1; j >= 0; --j) {
        auto [parent, bus] = history[j][p];
        result[j] = bus;
        p = parent;
    }
    return n;
}
