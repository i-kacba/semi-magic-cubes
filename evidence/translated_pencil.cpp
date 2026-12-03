// Signed control for the shared-gap search.
//
//   c++ -std=c++17 -O2 -o translated_pencil translated_pencil.cpp
//   ./translated_pencil 6000              # integer cube roots in [-N, N], zero included
//   ./translated_pencil 120 --squares     # control: squares of roots in [0, N]
//
// A row is x < y < z with gaps p = y^k - x^k < q = z^k - x^k (k = 3, or 2 for the
// control). As in search.cpp, keep the differences with at least three starts,
// group the pairs (p, q) occurring at a common start, and report every group with
// three or more starts. A group of three rows is an additive grid; it is printed
// with a flag saying whether its nine values are distinct.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s N [--squares]\n", argv[0]); return 2; }
  const ll N = atoll(argv[1]);
  const bool sq = argc > 2 && string(argv[2]) == "--squares";
  const ll lo = sq ? 0 : -N;
  auto pw = [&](ll a) { return sq ? a * a : a * a * a; };
  auto root = [&](ll n) -> ll {  // exact integer k-th root or LLONG_MIN
    long double r = sq ? sqrtl((long double)n) : cbrtl((long double)n);
    for (ll t = llroundl(r) - 2; t <= llroundl(r) + 2; t++)
      if ((!sq || t >= 0) && pw(t) == n) return t;
    return LLONG_MIN;
  };

  vector<pair<ll, ll>> diff;  // (difference, start root)
  for (ll a = lo; a <= N; a++)
    for (ll b = a + 1; b <= N; b++) diff.push_back({pw(b) - pw(a), a});
  sort(diff.begin(), diff.end());
  vector<pair<ll, ll>> keep;  // (start root, difference) for differences with >= 3 starts
  size_t kept = 0;
  for (size_t i = 0, j; i < diff.size(); i = j) {
    for (j = i; j < diff.size() && diff[j].first == diff[i].first; j++) {}
    if (j - i >= 3) { kept++; for (size_t k = i; k < j; k++) keep.push_back({diff[k].second, diff[k].first}); }
  }
  vector<pair<ll, ll>>().swap(diff);
  sort(keep.begin(), keep.end());

  struct Row { ll p, q, x; };
  vector<Row> rows;
  for (size_t i = 0, j; i < keep.size(); i = j) {
    for (j = i; j < keep.size() && keep[j].first == keep[i].first; j++) {}
    for (size_t k = i; k < j; k++)
      for (size_t l = k + 1; l < j; l++) rows.push_back({keep[k].second, keep[l].second, keep[i].first});
  }
  sort(rows.begin(), rows.end(), [](const Row &a, const Row &b) { return tie(a.p, a.q, a.x) < tie(b.p, b.q, b.x); });

  size_t two = 0, three = 0, grids = 0, distinct = 0;
  bool source_pair = false;
  for (size_t i = 0, j; i < rows.size(); i = j) {
    for (j = i; j < rows.size() && rows[j].p == rows[i].p && rows[j].q == rows[i].q; j++) {}
    if (j - i >= 2) two++;
    if (!sq && rows[i].p == 4118877 && rows[i].q == 235655784 && j - i >= 2) source_pair = true;
    if (j - i < 3) continue;
    three++;
    for (size_t a = i; a < j; a++)
      for (size_t b = a + 1; b < j; b++)
        for (size_t c = b + 1; c < j; c++) {
          set<ll> vals; vector<ll> r;
          for (size_t t : {a, b, c}) {
            ll x = rows[t].x, v = pw(x);
            r.push_back(x); r.push_back(root(v + rows[i].p)); r.push_back(root(v + rows[i].q));
            vals.insert(v); vals.insert(v + rows[i].p); vals.insert(v + rows[i].q);
          }
          grids++;
          if (vals.size() == 9) distinct++;
          if (grids <= 5) {
            printf("%s gaps %lld %lld roots", vals.size() == 9 ? "distinct" : "repeated", rows[i].p, rows[i].q);
            for (ll x : r) printf(" %lld", x);
            printf("\n");
          }
        }
  }
  printf("%s N=%lld: %zu differences with >=3 starts, %zu row candidates, %zu gap pairs with >=2 rows, "
         "%zu gap pairs with >=3 rows, %zu grids, %zu with nine distinct values",
         sq ? "squares" : "signed cubes", N, kept, rows.size(), two, three, grids, distinct);
  if (!sq) printf(", source pair (4118877,235655784) %s", source_pair ? "seen with two rows" : "NOT seen");
  printf("\n");
}
