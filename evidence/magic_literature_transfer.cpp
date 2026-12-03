// Signed variant of the translated-triple search (magic_literature_transfer.md).
//
// Roots range over [-N, N] (zero and negative cubes allowed). A 3x3 semi-magic
// square of nine distinct integer cubes is equivalent to three disjoint triples
// {X, X+p, X+q} of cubes with common gaps 0 < p < q (README.md, Latin-square
// rearrangement; the argument never uses positivity). The program lists every
// gap pair (p,q) attained at three or more starts X inside the root bound and
// reports each set of three starts whose nine values are distinct.
//
//   c++ -std=c++17 -O3 -o /tmp/mlt-signed magic_literature_transfer.cpp
//   /tmp/mlt-signed 3000        # cubes, roots in [-3000, 3000]
//   /tmp/mlt-signed 6 1         # control: first powers in [-6, 6] must give grids
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>

using i128 = __int128;
using i64 = long long;

static void print128(i128 v) {
  if (v < 0) { putchar('-'); v = -v; }
  char buf[64]; int n = 0;
  do { buf[n++] = char('0' + int(v % 10)); v /= 10; } while (v);
  while (n) putchar(buf[--n]);
}

int main(int argc, char** argv) {
  const i64 N = argc > 1 ? atoll(argv[1]) : 1000;
  const int e = argc > 2 ? atoi(argv[2]) : 3;
  auto pw = [e](i64 x) { i128 r = 1; for (int t = 0; t < e; ++t) r *= x; return r; };
  // Every positive difference b^3 - a^3 with -N <= a < b <= N, keyed by value.
  std::vector<std::pair<i128, int>> diffs;  // (difference, start root a)
  diffs.reserve(size_t((2 * N + 1) * N));
  for (i64 a = -N; a <= N; ++a)
    for (i64 b = a + 1; b <= N; ++b)
      diffs.push_back({pw(b) - pw(a), int(a)});
  std::sort(diffs.begin(), diffs.end());
  // Keep differences with at least three starts: each gap of a witness needs three.
  std::map<i64, std::vector<i128>> gapsAtStart;  // start root -> retained gaps
  size_t kept = 0;
  for (size_t i = 0; i < diffs.size();) {
    size_t j = i;
    while (j < diffs.size() && diffs[j].first == diffs[i].first) ++j;
    if (j - i >= 3) {
      ++kept;
      for (size_t k = i; k < j; ++k) gapsAtStart[diffs[k].second].push_back(diffs[i].first);
    }
    i = j;
  }
  diffs.clear(); diffs.shrink_to_fit();
  // Group ordered gap pairs (p<q) by the starts that carry both.
  std::map<std::pair<i128, i128>, std::vector<i64>> starts;
  for (auto& [a, gaps] : gapsAtStart) {
    std::sort(gaps.begin(), gaps.end());
    for (size_t i = 0; i < gaps.size(); ++i)
      for (size_t j = i + 1; j < gaps.size(); ++j) starts[{gaps[i], gaps[j]}].push_back(a);
  }
  size_t triplesPairs = 0, witnesses = 0;
  for (auto& [pq, xs] : starts) {
    if (xs.size() < 3) continue;
    ++triplesPairs;
    for (size_t i = 0; i < xs.size(); ++i)
      for (size_t j = i + 1; j < xs.size(); ++j)
        for (size_t k = j + 1; k < xs.size(); ++k) {
          std::set<i128> vals;
          for (i64 x : {xs[i], xs[j], xs[k]}) {
            i128 c = pw(x);
            vals.insert(c); vals.insert(c + pq.first); vals.insert(c + pq.second);
          }
          if (vals.size() != 9) continue;
          if (++witnesses > 5) continue;
          printf("WITNESS p="); print128(pq.first); printf(" q="); print128(pq.second);
          printf(" starts=%lld,%lld,%lld\n", xs[i], xs[j], xs[k]);
        }
  }
  printf("N=%lld exponent=%d retained_differences=%zu gap_pairs_with_3_starts=%zu witnesses=%zu\n", N, e, kept,
         triplesPairs, witnesses);
  return 0;
}
