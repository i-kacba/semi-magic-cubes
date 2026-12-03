#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::int64_t;
using Triple = std::array<int, 3>;
using EdgeIds = std::array<std::size_t, 3>;
using Support = std::array<int, 9>;

Integer cube(Integer n) {
    return n * n * n;
}

int cubeRoot(Integer n) {
    int root = 0;
    while (cube(root + 1) <= n) {
        ++root;
    }
    return root;
}

// For each a, walk (b,c) monotonically through the search rectangle.
std::vector<Triple> representations(Integer sum, const std::vector<Integer>& powers) {
    const int limit = static_cast<int>(powers.size()) - 1;
    std::vector<Triple> edges;
    for (int a = 1; a + 2 <= limit; ++a) {
        if (powers[a] + powers[a + 1] + powers[a + 2] > sum) {
            break;
        }
        int b = a + 1;
        int c = limit;
        const Integer remaining = sum - powers[a];
        while (b < c) {
            const Integer pair = powers[b] + powers[c];
            if (pair < remaining) {
                ++b;
            } else if (pair > remaining) {
                --c;
            } else {
                edges.push_back({a, b, c});
                ++b;
                --c;
            }
        }
    }
    return edges;
}

std::vector<Triple> twoCore(std::vector<Triple> edges, int limit) {
    while (true) {
        std::vector<int> degree(limit + 1);
        for (const auto& edge : edges) {
            for (int root : edge) {
                ++degree[root];
            }
        }
        const auto previous = edges.size();
        edges.erase(std::remove_if(edges.begin(), edges.end(), [&](const Triple& edge) {
            return std::any_of(edge.begin(), edge.end(), [&](int root) { return degree[root] == 1; });
        }), edges.end());
        if (edges.size() == previous) {
            return edges;
        }
    }
}

void printEdge(const Triple& edge) {
    std::cout << ' ' << edge[0] << ',' << edge[1] << ',' << edge[2];
}

void verifyAndPrintSquare(const std::vector<Triple>& edges, const EdgeIds& rows,
                          const EdgeIds& cols, Integer sum, const std::vector<Integer>& powers) {
    std::array<Integer, 3> columnSums{};
    Support entries{};
    std::cout << "  square";
    for (std::size_t i = 0; i < 3; ++i) {
        Integer rowSum = 0;
        Triple row{};
        for (std::size_t j = 0; j < 3; ++j) {
            Triple intersection{};
            const auto& left = edges[rows[i]];
            const auto& right = edges[cols[j]];
            const auto end = std::set_intersection(left.begin(), left.end(), right.begin(),
                                                   right.end(), intersection.begin());
            if (end != intersection.begin() + 1) {
                throw std::logic_error("matching does not have singleton intersections");
            }
            const int root = intersection.front();
            if (root <= 0) {
                throw std::logic_error("nonpositive root");
            }
            row[j] = root;
            entries[3 * i + j] = root;
            rowSum += powers[root];
            columnSums[j] += powers[root];
        }
        if (rowSum != sum) {
            throw std::logic_error("wrong row sum");
        }
        printEdge(row);
    }
    std::sort(entries.begin(), entries.end());
    if (std::adjacent_find(entries.begin(), entries.end()) != entries.end() ||
        std::any_of(columnSums.begin(), columnSums.end(), [&](Integer value) { return value != sum; })) {
        throw std::logic_error("wrong column sum or repeated root");
    }
    std::cout << '\n';
}

struct TradeCount {
    std::size_t matchings = 0;
    std::size_t trades = 0;
};

// A vertex of a trade lies on one edge in each partition, so peeling degree-one
// vertices preserves every trade. Use the complete nine-root support as the key.
TradeCount trades(const std::vector<Triple>& edges, Integer sum,
                  const std::vector<Integer>& powers) {
    TradeCount count;
    std::map<Support, std::vector<EdgeIds>> partitions;
    for (std::size_t i = 0; i < edges.size(); ++i) {
        for (std::size_t j = i + 1; j < edges.size(); ++j) {
            for (std::size_t k = j + 1; k < edges.size(); ++k) {
                Support support{edges[i][0], edges[i][1], edges[i][2],
                                edges[j][0], edges[j][1], edges[j][2],
                                edges[k][0], edges[k][1], edges[k][2]};
                std::sort(support.begin(), support.end());
                if (std::adjacent_find(support.begin(), support.end()) != support.end()) {
                    continue;
                }
                ++count.matchings;
                const EdgeIds current{i, j, k};
                auto& previous = partitions[support];
                for (const auto& other : previous) {
                    EdgeIds intersection{};
                    const auto end = std::set_intersection(current.begin(), current.end(),
                                                           other.begin(), other.end(), intersection.begin());
                    if (end == intersection.begin()) {
                        ++count.trades;
                        verifyAndPrintSquare(edges, current, other, sum, powers);
                    }
                }
                previous.push_back(current);
            }
        }
    }
    return count;
}

struct Result {
    std::size_t edges;
    std::size_t core;
    std::size_t allTrades;
};

Result run(const std::string& label, Integer sum, bool linear = false) {
    if (sum <= 0 || sum > 1'000'000'000'000LL) {
        throw std::invalid_argument("sum outside the supported exact-arithmetic range");
    }
    const int limit = linear ? 9 : cubeRoot(sum);
    std::vector<Integer> powers(limit + 1);
    for (int root = 1; root <= limit; ++root) {
        powers[root] = linear ? root : cube(root);
    }
    const auto edges = representations(sum, powers);
    const auto core = twoCore(edges, limit);
    std::cout << label << " sum=" << sum << " max_root=" << limit << '\n';
    for (const auto& edge : edges) {
        if (powers[edge[0]] + powers[edge[1]] + powers[edge[2]] != sum) {
            throw std::logic_error("wrong edge sum");
        }
        printEdge(edge);
    }
    std::cout << '\n';
    const auto result = trades(core, sum, powers);
    std::cout << "  edges=" << edges.size() << " core=" << core.size()
              << " core_matchings=" << result.matchings << " trades=" << result.trades << '\n';
    return {edges.size(), core.size(), result.trades};
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--controls") {
        const auto loShu = run("Lo Shu (first powers 1 through 9)", 15, true);
        const auto six = run("A347362(6)", 5401404);
        const auto boyer = run("Boyer", 241801435);
        if (loShu.allTrades == 0 || six.edges != 6 || six.core != 0 ||
            six.allTrades != 0 || boyer.allTrades != 0) {
            throw std::logic_error("a control failed");
        }
        return 0;
    }
    if (argc != 1) {
        throw std::invalid_argument("use --controls or supply LABEL SUM pairs on stdin");
    }
    std::string label;
    Integer sum;
    std::size_t caseCount = 0;
    std::size_t tradeCount = 0;
    while (std::cin >> label >> sum) {
        ++caseCount;
        tradeCount += run(label, sum).allTrades;
    }
    if (!std::cin.eof() || caseCount == 0) {
        throw std::invalid_argument("expected a nonempty seed list");
    }
    std::cout << "sums=" << caseCount << " total_trades=" << tradeCount << '\n';
    return tradeCount == 0 ? 0 : 42;
}
