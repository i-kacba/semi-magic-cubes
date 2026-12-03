// Signed stress test for the sign-free two-point bridge in literature_sumsets.md.
// Searches for three distinct integers t with t, t+p, t+q all NONZERO integer cubes
// (roots of either sign, |root| <= R), for a common pair 0 < p < q.
// Usage: literature_sumsets R        (R <= 32767)
//        literature_sumsets --seeds R  (two bounded rows, third row at any height)
//        literature_sumsets --pairs < gap-pairs.txt  (all signed rows of given pairs)
//        literature_sumsets --control
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <string>
#include <tuple>
#include <vector>

using I = std::int64_t;
using U = std::uint64_t;
constexpr U index_bits = 16;
constexpr U index_mask = (U{1} << index_bits) - 1;

struct Row {
    I small, large, start;
    auto key() const { return std::tie(small, large); }
};

static std::size_t two_by_three = 0;
static std::size_t reflected = 0;

using W = __int128;

static bool signed_cube(W v, W& root) {
    if (v == 0) return false;
    const bool negative = v < 0;
    const W a = negative ? -v : v;
    W r = W(std::llround(std::cbrt(static_cast<long double>(a))));
    while (r > 0 && r * r * r > a) --r;
    while ((r + 1) * (r + 1) * (r + 1) <= a) ++r;
    if (r * r * r != a) return false;
    root = negative ? -r : r;
    return true;
}

static W isqrt128(W v) {
    W r = W(std::llround(std::sqrt(static_cast<long double>(v))));
    while (r > 0 && r * r > v) --r;
    while ((r + 1) * (r + 1) <= v) ++r;
    return r;
}

// All signed nonzero x with x^3 + d a nonzero cube, without a root bound:
// with delta = y - x > 0, d = delta * (3 s^2 + delta^2) / 4 for s = 2x + delta,
// so delta divides d and delta^3 <= 4d.
static std::vector<W> pair_starts(W d) {
    std::vector<W> starts;
    const I d64 = static_cast<I>(d);  // d <= 2 * 32767^3 fits in 64 bits
    for (I delta64 = 1; W(delta64) * delta64 * delta64 <= 4 * d; ++delta64) {
        if (d64 % delta64) continue;
        const W delta = delta64;
        const W rest = 4 * (d / delta) - delta * delta;
        if (rest < 0 || rest % 3) continue;
        const W s = isqrt128(rest / 3);
        if (s * s != rest / 3) continue;
        for (const W sign : {W(1), W(-1)}) {
            const W twice = sign * s - delta;
            if (twice % 2) continue;
            const W x = twice / 2;
            if (x == 0 || x + delta == 0) continue;
            if (std::find(starts.begin(), starts.end(), x) == starts.end()) starts.push_back(x);
            if (s == 0) break;
        }
    }
    return starts;
}

// Random-cube model: an integer m is a cube with probability |m|^(-2/3) / 3.
static long double accidental = 0;

static void add_density(W m) {
    if (m != 0) accidental += std::pow(std::fabs(static_cast<long double>(m)), -2.0L / 3) / 3;
}

// Every integer t (any height) with t, t+p, t+q nonzero cubes.
static std::vector<W> global_rows(W p, W q) {
    std::vector<W> rows;
    W root;
    if (p <= q - p) {
        for (const W x : pair_starts(p)) {
            const W t = x * x * x;
            if (signed_cube(t + q, root)) rows.push_back(t);
            else add_density(t + q);
        }
    } else {
        for (const W y : pair_starts(q - p)) {
            const W t = y * y * y - p;
            if (signed_cube(t, root)) rows.push_back(t);
            else add_density(t);
        }
    }
    std::sort(rows.begin(), rows.end());
    return rows;
}

static bool search(const std::vector<I>& values, bool verbose) {
    std::vector<U> diffs;
    diffs.reserve(values.size() * (values.size() - 1) / 2);
    for (U lo = 0; lo < values.size(); ++lo)
        for (U hi = lo + 1; hi < values.size(); ++hi)
            diffs.push_back((U(values[hi] - values[lo]) << index_bits) | lo);
    std::sort(diffs.begin(), diffs.end());

    std::vector<std::vector<I>> eligible(values.size());
    std::size_t repeated = 0;
    for (std::size_t first = 0; first < diffs.size();) {
        const U gap = diffs[first] >> index_bits;
        std::size_t last = first + 1;
        while (last < diffs.size() && (diffs[last] >> index_bits) == gap) ++last;
        if (last - first >= 3) {
            ++repeated;
            for (std::size_t i = first; i < last; ++i) eligible[diffs[i] & index_mask].push_back(I(gap));
        }
        first = last;
    }
    const std::size_t pair_count = diffs.size();
    std::vector<U>().swap(diffs);

    std::vector<Row> rows;
    for (U lo = 0; lo < values.size(); ++lo) {
        const auto& g = eligible[lo];
        for (std::size_t i = 0; i < g.size(); ++i)
            for (std::size_t j = i + 1; j < g.size(); ++j) rows.push_back({g[i], g[j], values[lo]});
    }
    std::sort(rows.begin(), rows.end(), [](const Row& a, const Row& b) { return a.key() < b.key(); });

    bool found = false;
    std::size_t max_mult = 0;
    two_by_three = 0;
    for (std::size_t first = 0; first < rows.size();) {
        std::size_t last = first + 1;
        while (last < rows.size() && rows[last].key() == rows[first].key()) ++last;
        max_mult = std::max(max_mult, last - first);
        if (last - first >= 2) {
            ++two_by_three;
            // Reflection (x,y) -> (-y,-x) of one shared pair: t1 + t2 in {-p, -q, -p-q}.
            const I p = rows[first].small, q = rows[first].large;
            for (std::size_t i = first; i < last; ++i)
                for (std::size_t j = i + 1; j < last; ++j) {
                    const I sum = rows[i].start + rows[j].start;
                    if (sum == -p || sum == -q || sum == -p - q) ++reflected;
                }
        }
        for (std::size_t i = first; i + 2 < last; ++i)
            for (std::size_t j = i + 1; j + 1 < last; ++j)
                for (std::size_t k = j + 1; k < last; ++k) {
                    std::array<I, 9> v{};
                    const std::array<I, 3> s{rows[i].start, rows[j].start, rows[k].start};
                    for (int r = 0; r < 3; ++r) {
                        v[3 * r] = s[r];
                        v[3 * r + 1] = s[r] + rows[first].small;
                        v[3 * r + 2] = s[r] + rows[first].large;
                    }
                    std::sort(v.begin(), v.end());
                    if (std::adjacent_find(v.begin(), v.end()) != v.end()) continue;
                    found = true;
                    if (verbose) {
                        std::cout << "SIGNED_WITNESS p=" << rows[first].small << " q=" << rows[first].large
                                  << " starts=" << s[0] << ',' << s[1] << ',' << s[2] << '\n';
                    }
                }
        first = last;
    }
    if (verbose)
        std::cerr << "pairs=" << pair_count << " gaps_with_3_starts=" << repeated
                  << " eligible_rows=" << rows.size() << " gap_pairs_with_2_rows=" << two_by_three
                  << " max_rows_per_gap_pair=" << max_mult << " reflected_row_pairs=" << reflected << '\n';
    return found;
}

// Every 2x3 sub-grid with six bounded roots: two starts sharing two gaps.
// Each such gap pair is completed exactly by global_rows, with no root bound.
static bool complete_two_row_seeds(const std::vector<I>& values) {
    std::vector<U> diffs;
    diffs.reserve(values.size() * (values.size() - 1) / 2);
    for (U lo = 0; lo < values.size(); ++lo)
        for (U hi = lo + 1; hi < values.size(); ++hi)
            diffs.push_back((U(values[hi] - values[lo]) << index_bits) | lo);
    std::sort(diffs.begin(), diffs.end());
    struct Shared {
        std::uint32_t starts;
        I gap;
        bool operator<(const Shared& o) const { return std::tie(starts, gap) < std::tie(o.starts, o.gap); }
    };
    std::vector<Shared> shared;
    for (std::size_t first = 0; first < diffs.size();) {
        const U gap = diffs[first] >> index_bits;
        std::size_t last = first + 1;
        while (last < diffs.size() && (diffs[last] >> index_bits) == gap) ++last;
        for (std::size_t i = first; i < last; ++i)
            for (std::size_t j = i + 1; j < last; ++j) {
                U a = diffs[i] & index_mask, b = diffs[j] & index_mask;
                if (a > b) std::swap(a, b);
                shared.push_back({std::uint32_t((a << index_bits) | b), I(gap)});
            }
        first = last;
    }
    const std::size_t pair_count = diffs.size();
    std::vector<U>().swap(diffs);
    std::sort(shared.begin(), shared.end());

    std::size_t seeds = 0, reflected_seeds = 0, max_rows = 0;
    bool found = false;
    for (std::size_t first = 0; first < shared.size();) {
        std::size_t last = first + 1;
        while (last < shared.size() && shared[last].starts == shared[first].starts) ++last;
        const I t1 = values[shared[first].starts >> index_bits];
        const I t2 = values[shared[first].starts & index_mask];
        for (std::size_t i = first; i < last; ++i)
            for (std::size_t j = i + 1; j < last; ++j) {
                const I p = shared[i].gap, q = shared[j].gap;
                ++seeds;
                const I sum = t1 + t2;
                if (sum == -p || sum == -q || sum == -p - q) ++reflected_seeds;
                const auto global = global_rows(p, q);
                if (!std::binary_search(global.begin(), global.end(), W(t1)) ||
                    !std::binary_search(global.begin(), global.end(), W(t2))) {
                    std::cerr << "completion missed a bounded row p=" << p << " q=" << q << '\n';
                    std::exit(2);
                }
                max_rows = std::max(max_rows, global.size());
                if (global.size() >= 3) {
                    found = true;
                    std::cout << "SIGNED_GLOBAL_ROWS p=" << p << " q=" << q << " rows=" << global.size() << '\n';
                }
            }
        first = last;
    }
    std::cerr << "pairs=" << pair_count << " shared_gap_records=" << shared.size() << " two_row_seeds=" << seeds
              << " reflected_seeds=" << reflected_seeds << " max_global_rows=" << max_rows
              << " random_model_expected_third_rows=" << double(accidental) << '\n';
    return found;
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--pairs") {
        // Read gap pairs "p q" from stdin; count all signed rows at any height.
        std::size_t count = 0, most = 0, with_signed = 0;
        long long p, q;
        while (std::cin >> p >> q) {
            const auto global = global_rows(p, q);
            ++count;
            most = std::max(most, global.size());
            if (std::any_of(global.begin(), global.end(), [](W t) { return t < 0; })) ++with_signed;
            if (global.size() >= 3) std::cout << "SIGNED_GLOBAL_ROWS p=" << p << " q=" << q << '\n';
        }
        std::cout << "pairs=" << count << " max_signed_global_rows=" << most
                  << " pairs_with_a_negative_row=" << with_signed
                  << " random_model_expected_third_rows=" << double(accidental) << '\n';
        return 0;
    }
    const bool seeds = argc == 3 && std::string(argv[1]) == "--seeds";
    if (argc != 2 && !seeds) {
        std::cerr << "usage: literature_sumsets [--seeds] R | --control\n";
        return 2;
    }
    if (std::string(argv[1]) == "--control") {
        // Positive control: the integers 1..9 are an additive grid {1,2,3}+{0,3,6}.
        // Negative control: drop 9.
        std::vector<I> all{1, 2, 3, 4, 5, 6, 7, 8, 9};
        std::vector<I> eight{1, 2, 3, 4, 5, 6, 7, 8};
        std::vector<I> negatives{-9, -8, -7, -6, -5, -4, -3, -2, -1};
        if (!search(all, false) || search(eight, false) || !search(negatives, false)) {
            std::cerr << "control failed\n";
            return 2;
        }
        std::cout << "controls passed\n";
        return 0;
    }
    const I r = std::stoll(argv[argc - 1]);
    if (r < 1 || 2 * r > I(index_mask)) {
        std::cerr << "R must be between 1 and 32767\n";
        return 2;
    }
    std::vector<I> cubes;
    for (I n = -r; n <= r; ++n)
        if (n != 0) cubes.push_back(n * n * n);
    if (seeds) {
        const bool found = complete_two_row_seeds(cubes);
        std::cout << (found ? "signed gap pair with three rows found" : "every two-row seed has exactly two rows")
                  << " for nonzero roots |n| <= " << r << '\n';
        return 0;
    }
    const bool found = search(cubes, true);
    std::cout << (found ? "signed witness found" : "no signed grid") << " with nonzero roots |n| <= " << r
              << '\n';
    return 0;
}
