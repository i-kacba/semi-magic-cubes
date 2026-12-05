#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>

using Integer = std::int64_t;
using Point = std::pair<Integer, Integer>;
using Index = std::uint16_t;
using Pair = std::pair<Index, Index>;

Point multiply(Point x, Point y, Integer trace, Integer constant) {
    return {x.first * y.first + constant * x.second * y.second,
            x.first * y.second + x.second * y.first + trace * x.second * y.second};
}

Point difference(Point x, Point y) {
    return {x.first - y.first, x.second - y.second};
}

// Equal differences always have equal fingerprints. Collisions are resolved by
// comparing both integer coordinates before any edge is retained.
std::uint64_t fingerprint(Point x) {
    return std::uint64_t(x.first) * UINT64_C(0x9e3779b97f4a7c15) +
           std::uint64_t(x.second) * UINT64_C(0xd1b54a32d192ed03);
}

constexpr unsigned shard_count = 128;
constexpr unsigned shard_mask = shard_count - 1;
constexpr unsigned radix_bits = 11;
constexpr unsigned radix_size = 1u << radix_bits;

struct Record {
    std::uint32_t key;
    Index low;
    Index high;
};

struct CubeIndex {
    std::uint64_t fingerprint;
    Index index;
};

void radix_sort(std::vector<Record>& records, std::vector<Record>& scratch) {
    std::array<std::array<std::size_t, radix_size>, 3> counts{};
    for (const Record& record : records) {
        counts[0][record.key & (radix_size - 1)]++;
        counts[1][(record.key >> radix_bits) & (radix_size - 1)]++;
        counts[2][record.key >> (2 * radix_bits)]++;
    }
    scratch.resize(records.size());
    for (unsigned pass = 0; pass < 3; ++pass) {
        std::size_t offset = 0;
        for (auto& count : counts[pass]) {
            std::swap(offset, count);
            offset += count;
        }
        for (const Record& record : records) {
            unsigned digit = (record.key >> (pass * radix_bits)) & (radix_size - 1);
            scratch[counts[pass][digit]++] = record;
        }
        records.swap(scratch);
    }
}

struct Gap {
    Point delta;
    std::vector<Pair> pairs;
};

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "usage: search squarefree_d_or_0 B\n";
        return 2;
    }
    const auto started = std::chrono::steady_clock::now();
    int d = std::stoi(argv[1]);
    int bound = std::stoi(argv[2]);
    if (d < -10000 || d > 10000 || d == 1 || bound < 1 ||
        bound > (d == 0 ? 10000 : 127)) {
        throw std::invalid_argument("unsupported d or bound");
    }
    for (int p = 2; d != 0 && p * p <= std::abs(d); ++p) {
        if (d % (p * p) == 0) {
            throw std::invalid_argument("d must be squarefree");
        }
    }
    const Integer trace = (d % 4 + 4) % 4 == 1;
    const Integer constant = trace ? (d - 1) / 4 : d;
    std::map<Point, Point> cube_to_root;
    const int second_bound = d == 0 ? 0 : bound;
    for (Integer a = -bound; a <= bound; ++a) {
        for (Integer b = -second_bound; b <= second_bound; ++b) {
            Point root{a, b};
            if (root == Point{0, 0}) continue;
            Point square = multiply(root, root, trace, constant);
            cube_to_root.try_emplace(multiply(square, root, trace, constant), root);
        }
    }

    std::vector<Point> cubes, roots;
    std::vector<std::uint64_t> fingerprints;
    std::array<std::vector<CubeIndex>, shard_count> by_residue;
    for (auto [cube, root] : cube_to_root) {
        std::uint64_t hash = fingerprint(cube);
        by_residue[hash & shard_mask].push_back({hash, Index(cubes.size())});
        fingerprints.push_back(hash);
        cubes.push_back(cube);
        roots.push_back(root);
    }
    const unsigned size = cubes.size();
    for (unsigned i = 0; i < size; ++i) {
        if (difference({0, 0}, cubes[i]) != cubes[size - 1 - i])
            throw std::logic_error("asymmetric cube list");
    }

    std::vector<Gap> gaps;
    std::vector<Record> records, scratch;
    std::vector<std::pair<Point, Pair>> exact;
    std::uint64_t pair_count = 0;
    std::uint64_t retained_pairs = 0;
    for (unsigned shard = 0; shard < shard_count; ++shard) {
        records.clear();
        for (unsigned low = 0; low < size / 2; ++low) {
            const auto from = fingerprints[low];
            const auto& bucket = by_residue[(from + shard) & shard_mask];
            // Among the positive-gap pairs (low, high) and (-high, -low),
            // keep the one with smaller low, including a self-pair once.
            auto begin = std::upper_bound(bucket.begin(), bucket.end(), low,
                [](unsigned id, CubeIndex cube) { return id < cube.index; });
            unsigned upper = size - 1 - low;
            for (auto it = begin; it != bucket.end() && it->index <= upper; ++it) {
                records.push_back({std::uint32_t((it->fingerprint - from) >> 32),
                                   Index(low), it->index});
            }
        }
        pair_count += records.size();
        radix_sort(records, scratch);
        for (auto first = records.begin(); first != records.end();) {
            auto last = first + 1;
            while (last != records.end() && first->key == last->key) ++last;
            if (last - first > 1) {
                exact.clear();
                for (auto it = first; it != last; ++it) {
                    exact.push_back({difference(cubes[it->high], cubes[it->low]),
                                     {it->low, it->high}});
                }
                std::sort(exact.begin(), exact.end());
                for (auto a = exact.begin(); a != exact.end();) {
                    auto b = a + 1;
                    while (b != exact.end() && a->first == b->first) ++b;
                    if (b - a >= 2) {
                        // The involution has at most one fixed pair per gap.
                        // Two representatives therefore give at least three edges.
                        Gap gap{a->first, {}};
                        for (auto it = a; it != b; ++it) {
                            auto [x, y] = it->second;
                            gap.pairs.emplace_back(x, y);
                            if (x + y != size - 1)
                                gap.pairs.emplace_back(size - 1 - y, size - 1 - x);
                        }
                        std::sort(gap.pairs.begin(), gap.pairs.end());
                        retained_pairs += gap.pairs.size();
                        gaps.push_back(std::move(gap));
                    }
                    a = b;
                }
            }
            first = last;
        }
    }
    if (pair_count != std::uint64_t(size / 2) * (size / 2))
        throw std::logic_error("pair enumeration count");

    std::sort(gaps.begin(), gaps.end(), [](const Gap& a, const Gap& b) {
        return a.delta < b.delta;
    });
    auto find_gap = [&](Point delta) -> const Gap* {
        auto it = std::lower_bound(gaps.begin(), gaps.end(), delta,
            [](const Gap& gap, Point value) { return gap.delta < value; });
        return it != gaps.end() && it->delta == delta ? &*it : nullptr;
    };

    std::uint64_t grids = 0;
    for (const Gap& horizontal : gaps) {
        const auto& pairs = horizontal.pairs;
        for (unsigned i = 0; i + 2 < pairs.size(); ++i) {
            for (unsigned j = i + 1; j + 1 < pairs.size(); ++j) {
                auto [x0, y0] = pairs[i];
                auto [x1, y1] = pairs[j];
                if (y0 == x1) continue;
                const Gap* vertical = find_gap(difference(cubes[y1], cubes[y0]));
                if (!vertical) continue;
                auto z = std::upper_bound(vertical->pairs.begin(), vertical->pairs.end(),
                                          Pair{y0, UINT16_MAX});
                for (; z != vertical->pairs.end(); ++z) {
                    auto [z0, z1] = *z;
                    if (z0 == x1 || z0 == y1) continue;
                    Point next_gap = difference(cubes[z0], cubes[y0]);
                    if (!find_gap(next_gap)) continue;
                    for (unsigned k = j + 1; k < pairs.size(); ++k) {
                        auto [x2, y2] = pairs[k];
                        Point target = difference(cubes[y2], difference(cubes[y0], cubes[z0]));
                        auto it = std::lower_bound(cubes.begin() + y2 + 1, cubes.end(), target);
                        if (it == cubes.end() || *it != target) continue;
                        Index z2 = it - cubes.begin();
                        std::array<Index, 9> cells{x0, y0, z0, x1, y1, z1, x2, y2, z2};
                        auto sorted = cells;
                        std::sort(sorted.begin(), sorted.end());
                        if (std::adjacent_find(sorted.begin(), sorted.end()) != sorted.end()) continue;
                        ++grids;
                        std::cout << "grid";
                        for (auto id : cells) {
                            auto [x, y] = roots[id];
                            std::cout << ' ' << x << ' ' << y;
                        }
                        std::cout << '\n';
                    }
                }
            }
        }
    }
    std::cout << "summary d=" << d << " B=" << bound << " cubes=" << size
              << " pairs=" << pair_count << " gaps=" << gaps.size() << " retained_pairs=" << retained_pairs
              << " grids=" << grids << " elapsed_s="
              << std::chrono::duration<double>(std::chrono::steady_clock::now() - started).count()
              << std::endl;
}
