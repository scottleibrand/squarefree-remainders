// Exact distribution by the incompatibility graph and its marginals.
// g++ -std=c++17 -O3 -Wall -Wextra graph.cpp -o graph
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;
using Row = std::pair<u64, u128>;
using Rows = std::vector<Row>;
using Weights = std::unordered_map<u64, u128>;

static std::string decimal(u128 x) {
  std::string s;
  do {
    s.push_back(static_cast<char>('0' + x % 10));
    x /= 10;
  } while (x);
  std::reverse(s.begin(), s.end());
  return s;
}

static unsigned shift(unsigned i) { return i ? i * (i-1u) / 2 : 0; }

// Labels for a new digit form a set partition. Process vertices in
// increasing order. There are p-k new labels after k blocks are used.
static void extend(unsigned p, unsigned todo, unsigned seen, unsigned *blocks,
                   unsigned k, u64 bad, u128 count, Rows& out) {
  if (!todo) {
    out.emplace_back(bad, count);
    return;
  }
  unsigned i = __builtin_ctz(todo), bit = 1u << i;
  for (unsigned j = 0; j < k; ++j) {
    u64 edges = u64(seen ^ blocks[j]) << shift(i);
    blocks[j] |= bit;
    extend(p, todo ^ bit, seen | bit, blocks, k, bad | edges, count, out);
    blocks[j] ^= bit;
  }
  if (k < p) {
    blocks[k] = bit;
    extend(p, todo ^ bit, seen | bit, blocks, k+1, bad | (u64(seen) << shift(i)),
           count * (p-k), out);
  }
}

struct Distribution {
  static constexpr unsigned N = 11; // 55 possible edges, stored in one word
  unsigned n = 0;
  u64 T = 1, states = 0;
  u128 M = 1;
  std::array<unsigned, N> d{}, m{};
  std::array<u64, N> adjacent{};
  std::array<std::int64_t, 1 << N> w{};
  Weights hist;
  Rows full;

  explicit Distribution(unsigned cutoff) {
    // D <= 37 ensures T < 9e13, 2^N T < 2^58, M < 2^84.
    std::map<std::pair<unsigned, unsigned>, unsigned> levels;
    for (unsigned p = 3; p <= cutoff; p += 2) {
      bool prime = true;
      for (unsigned f = 3; f*f <= p; f += 2)
        if (p % f == 0) prime = false;
      if (!prime) continue;
      if (n >= N) throw std::length_error("too many moduli");
      m[n] = p*p;
      M *= m[n];
      unsigned a = 1;
      do { ++d[n]; a = (2*a) % m[n]; } while (a != 1);
      T = std::lcm(T, u64(d[n]));
      unsigned remaining = d[n];
      for (unsigned f = 2; remaining > 1; ++f)
        for (unsigned q = 1; remaining % f == 0; ) {
          q *= f;
          remaining /= f;
          levels[{f,q}] |= 1u << n;
        }
      for (unsigned j = 0; j < n; ++j) {
        u64 pair = u64(1) << (shift(n)+j);
        adjacent[n] |= pair;
        adjacent[j] |= pair;
      }
      ++n;
    }
    for (unsigned mask = 0; mask < (1u << n); ++mask) {
      u64 q = 1;
      for (unsigned j = 0; j < n; ++j)
        if (mask & (1u << j)) q = std::lcm(q, u64(d[j]));
      w[mask] = static_cast<std::int64_t>(T / q);
      if (__builtin_parity(mask)) w[mask] *= -1;
    }

    std::vector<Rows> factors;
    for (const auto& [level, nodes] : levels) {
      unsigned blocks[N]{};
      factors.emplace_back();
      extend(level.first, nodes, 0, blocks, 0, 0, 1, factors.back());
    }
    std::sort(factors.begin(), factors.end(),
              [](const Rows& a, const Rows& b) { return a.size() < b.size(); });
    full.emplace_back(0, 1);
    for (const auto& factor : factors) {
      Weights next;
      for (auto [x, a] : full)
        for (auto [y, b] : factor)
          next[x | y] += a*b;
      full.assign(next.begin(), next.end());
    }
  }

  // All compatible subsets give one generalized CRT class. Its signed
  // contribution is (-1)^|S| T/lcm(d_i : i in S).
  u64 score(u64 graph, unsigned active) const {
    std::int64_t sum = static_cast<std::int64_t>(T);
    unsigned terms[1 << N];
    terms[0] = 0;
    unsigned len = 1;
    while (active) {
      const unsigned i = __builtin_ctz(active), bit = 1u << i;
      const unsigned row = unsigned(graph >> shift(i)) & (bit-1);
      unsigned limit = len;
      for (unsigned j = 0; j < limit; ++j) {
        if (terms[j] & row) continue;
        unsigned s = terms[j] | bit;
        terms[len++] = s;
        sum += w[s];
      }
      active ^= bit;
    }
    if (sum < 0 || u64(sum) > T) throw std::logic_error("invalid frequency");
    return u64(sum);
  }

  void visit(const Rows& rows, unsigned active, unsigned start, u128 inactive) {
    states += rows.size();
    for (auto [graph, count] : rows) hist[score(graph,active)] += count * inactive;
    for (unsigned i = start; i < n; ++i) {
      Weights merged;
      for (auto [graph,count] : rows) merged[graph & ~adjacent[i]] += count;
      Rows child;
      child.reserve(merged.size());
      // The projected graph ignores phase i. Each assignment of the
      // other vertices has exactly d[i] extensions.
      for (auto [graph,count] : merged) {
        if (count % d[i]) throw std::logic_error("nonintegral projection");
        child.emplace_back(graph, count / d[i]);
      }
      visit(child, active ^ (1u << i), i+1, inactive * (m[i]-d[i]));
    }
  }
};

int main(int argc, char** argv) {
  if (argc != 2) throw std::invalid_argument("expected cutoff in [3,37]");
  const int D = std::stoi(argv[1]);
  if (D < 3 || D > 37) throw std::invalid_argument("require 3 <= D <= 37");
  const auto start = std::chrono::steady_clock::now();
  Distribution c(D);
  c.visit(c.full, (1u << c.n)-1, 0, 1);
  std::chrono::duration<double> elapsed = std::chrono::steady_clock::now() - start;
  std::cerr << D << " " << c.states << " " << c.hist.size() << " " << elapsed.count() << "\n";
  std::vector<u64> keys;
  u128 total = 0;
  for (const auto &[s,count] : c.hist) {
    keys.push_back(s);
    total += count;
  }
  if (total != c.M) throw std::logic_error("histogram total mismatch");
  std::sort(keys.begin(), keys.end());
  std::cout << c.T << " " << decimal(c.M) << "\n";
  for (auto v : keys) std::cout << v << " " << decimal(c.hist.at(v)) << "\n";
}
