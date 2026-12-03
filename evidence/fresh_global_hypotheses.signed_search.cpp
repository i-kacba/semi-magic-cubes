// Signed relaxation of the 3x3 additive cube grid problem.
//
// A full grid is three translated triples (x^3, x^3+p, x^3+q), 0 < p < q,
// with the same (p, q) at three different bases x.  Here the roots may be
// negative (zero is excluded: a zero cell forces x^3 + y^3 = z^3).  The
// minimum shift is normalized to 0, so within a triple x < y < z.
//
// Every pair -B <= x < y <= B, x,y != 0 is enumerated in residue passes of
// p = y^3 - x^3 modulo PASSES to bound memory.  Gaps with at least three
// starts are kept; then pairs (p,q) of kept gaps at a common start are
// grouped.  Any group with three starts and nine distinct roots is printed.
//
//   g++ -O3 -march=native -std=c++17 -o signed_search fresh_global_hypotheses.signed_search.cpp
//   ./signed_search B [PASSES] [POWER]
//
// POWER defaults to 3.  POWER 1 and 2 are positive controls (additive grids
// of distinct integers / squares exist); even powers use positive roots only.
// Distinctness is tested on the nine values.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>

using i64 = long long;
using i128 = __int128;

struct Rep { i64 p; int x; int y; };

int main(int argc, char** argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s B [PASSES]\n", argv[0]); return 2; }
  const int B = atoi(argv[1]);
  const int PASSES = argc > 2 ? atoi(argv[2]) : 8;
  const int POWER = argc > 3 ? atoi(argv[3]) : 3;
  auto val = [POWER](int x) { i64 v = 1; for (int k = 0; k < POWER; ++k) v *= x; return v; };
  const int LO = (POWER % 2 == 0) ? 1 : -B;
  // start x -> list of (p, y) for kept gaps
  std::unordered_map<int, std::vector<std::pair<i64,int>>> by_start;
  size_t kept_gaps = 0, kept_reps = 0, mixed_sign_gaps = 0;
  for (int pass = 0; pass < PASSES; ++pass) {
    std::vector<Rep> reps;
    reps.reserve((size_t)B * B * 2 / PASSES + 1024);
    for (int x = LO; x <= B; ++x) {
      if (x == 0) continue;
      const i64 x3 = val(x);
      for (int y = x + 1; y <= B; ++y) {
        if (y == 0) continue;
        const i64 p = val(y) - x3;
        if ((i64)((unsigned long long)p % (unsigned long long)PASSES) != pass) continue;
        reps.push_back({p, x, y});
      }
    }
    std::sort(reps.begin(), reps.end(), [](const Rep& a, const Rep& b) {
      return a.p < b.p || (a.p == b.p && a.x < b.x);
    });
    for (size_t i = 0; i < reps.size();) {
      size_t j = i;
      while (j < reps.size() && reps[j].p == reps[i].p) ++j;
      if (j - i >= 3) {
        ++kept_gaps;
        bool mixed = false;
        for (size_t k = i; k < j; ++k) {
          by_start[reps[k].x].push_back({reps[k].p, reps[k].y});
          ++kept_reps;
          if (reps[k].x < 0 && reps[k].y > 0) mixed = true;
        }
        if (mixed) ++mixed_sign_gaps;
      }
      i = j;
    }
    fprintf(stderr, "pass %d/%d: %zu reps, kept gaps so far %zu\n", pass + 1, PASSES, reps.size(), kept_gaps);
  }
  // group (p,q) pairs
  struct Key { i64 p, q; bool operator<(const Key& o) const { return p < o.p || (p == o.p && q < o.q); } };
  std::map<Key, std::vector<std::array<int,3>>> groups;
  for (auto& kv : by_start) {
    auto& v = kv.second;
    std::sort(v.begin(), v.end());
    for (size_t a = 0; a < v.size(); ++a)
      for (size_t b = a + 1; b < v.size(); ++b) {
        if (v[a].first == v[b].first) continue;
        groups[{v[a].first, v[b].first}].push_back({kv.first, v[a].second, v[b].second});
      }
  }
  size_t two = 0, three = 0, found = 0;
  for (auto& g : groups) {
    if (g.second.size() >= 2) ++two;
    if (g.second.size() >= 3) {
      ++three;
      auto& t = g.second;
      for (size_t a = 0; a < t.size(); ++a)
        for (size_t b = a + 1; b < t.size(); ++b)
          for (size_t c = b + 1; c < t.size(); ++c) {
            std::set<i64> values;
            for (auto* r : {&t[a], &t[b], &t[c]}) for (int k = 0; k < 3; ++k) values.insert(val((*r)[k]));
            if (values.size() == 9) {
              ++found;
              printf("GRID p=%lld q=%lld | %d %d %d | %d %d %d | %d %d %d\n", g.first.p, g.first.q,
                     t[a][0], t[a][1], t[a][2], t[b][0], t[b][1], t[b][2], t[c][0], t[c][1], t[c][2]);
            }
          }
    }
  }
  printf("B=%d kept_gaps=%zu (mixed-sign %zu) kept_reps=%zu gap_pairs_with_2_starts=%zu with_3_starts=%zu grids=%zu\n",
         B, kept_gaps, mixed_sign_gaps, kept_reps, two, three, found);
  return 0;
}
