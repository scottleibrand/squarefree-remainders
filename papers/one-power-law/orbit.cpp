// Independent reference for 3 <= D <= 31. No graph partitions.
// Compile with g++ -std=c++17 -O3 -Wall -Wextra orbit.cpp -o orbit
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;

static std::string digits(u128 x) {
  std::string s;
  do {
    s.push_back(static_cast<char>('0' + x % 10));
    x /= 10;
  } while (x);
  return {s.rbegin(), s.rend()};
}

struct Counter {
  static constexpr int N = 10;
  using Bits = unsigned;
  // Common period <= 2,406,725,881,560. Total count < 2^74.
  std::array<u64, 1 << N> period{};
  std::array<std::int64_t, 1 << N> signed_term{};
  std::array<std::array<Bits, 1 << N>, N+1> terms{};
  std::array<std::array<unsigned, N>, N> shared{};
  std::array<int, N> label{};
  std::array<unsigned, N> d{}, square{};
  std::unordered_map<u64, u128> hist;
  unsigned n = 0;
  u64 leaves = 0, T;
  u128 M = 1;
  explicit Counter(unsigned D) {
    constexpr unsigned list[N] = {3,5,7,11,13,17,19,23,29,31};
    for (unsigned p : list) {
      if (p > D) break;
      square[n] = p*p;
      M *= square[n];
      unsigned a = 1;
      do {
        a = 2*a % square[n];
        ++d[n];
      } while (a != 1);
      for (unsigned j = 0; j < n; ++j) shared[n][j] = std::gcd(d[n], d[j]);
      ++n;
    }
    period[0] = 1;
    for (unsigned j = 0; j < n; ++j)
      for (Bits s = 0; s < (1u << j); ++s)
        period[s | (1u << j)] = std::lcm(period[s], u64(d[j]));
    T = period[(1u << n) - 1];
    for (Bits s = 0; s < (1u << n); ++s) {
      signed_term[s] = static_cast<std::int64_t>(T / period[s]);
      if (__builtin_parity(s)) signed_term[s] *= -1;
    }
    terms[0][0] = 0;
  }

  void walk(unsigned i, Bits active, unsigned len, std::int64_t score, u128 weight) {
    if (i >= n || i >= N) {
      assert(i == n);
      assert(0 <= score && u64(score) <= T);
      ++leaves;
      hist[u64(score)] += weight;
      return;
    }
    auto &old = terms[i];
    auto &next = terms[i+1];
    std::copy_n(old.data(), len, next.data());
    label[i] = -1;
    walk(i+1, active, len, score, weight * (square[i]-d[i]));
    const auto g = unsigned(std::gcd(period[active], u64(d[i])));
    const Bits bit = 1u << i;
    for (unsigned phase = 0; phase < g; ++phase) {
      label[i] = static_cast<int>(phase);
      Bits conflicts = 0;
      for (unsigned j = 0; j < i; ++j) {
        if (label[j] >= 0 && (label[i]-label[j]) % int(shared[i][j]) != 0)
          conflicts |= 1u << j;
      }
      unsigned k = len;
      auto value = score;
      for (unsigned j = 0; j < len; ++j) {
        if (old[j] & conflicts) continue;
        Bits ext = old[j] | bit;
        next[k++] = ext;
        value += signed_term[ext];
      }
      walk(i+1, active | bit, k, value, weight * (d[i]/g));
    }
  }
};

int main(int argc, char** argv) {
  if (argc != 2) throw std::invalid_argument("expected cutoff in [3,31]");
  const int D = std::stoi(argv[1]);
  if (D < 3 || D > 31) throw std::invalid_argument("require 3 <= D <= 31");
  const auto start = std::chrono::steady_clock::now();
  Counter c(D);
  c.walk(0, 0, 1, c.T, 1);
  std::chrono::duration<double> elapsed = std::chrono::steady_clock::now() - start;
  std::cerr << D << " " << c.leaves << " " << c.hist.size() << " " << elapsed.count() << "\n";
  std::vector<u64> keys;
  u128 total = 0;
  for (const auto &[s,count] : c.hist) {
    keys.push_back(s);
    total += count;
  }
  if (total != c.M) throw std::logic_error("histogram total mismatch");
  std::sort(keys.begin(), keys.end());
  std::cout << c.T << " " << digits(c.M) << "\n";
  for (auto v : keys) std::cout << v << " " << digits(c.hist.at(v)) << "\n";
}
