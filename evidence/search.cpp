#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <optional>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
constexpr Word index_bits = 16;
constexpr Word index_mask = (Word{1} << index_bits) - 1;

struct Gaps {
    Word small;
    Word large;
    Word start;

    auto key() const { return std::tie(small, large); }
};

using Witness = std::array<std::array<Word, 3>, 3>;
using GapStarts = std::unordered_map<Word, std::vector<Word>>;

static std::vector<Word> sorted_differences(const std::vector<Word>& values) {
    std::vector<Word> differences;
    differences.reserve(values.size() * (values.size() - 1) / 2);
    for (Word lower = 0; lower < values.size(); ++lower) {
        for (Word upper = lower + 1; upper < values.size(); ++upper) {
            differences.push_back(((values[upper] - values[lower]) << index_bits) | lower);
        }
    }
    std::sort(differences.begin(), differences.end());
    return differences;
}

static std::size_t end_of_gap(const std::vector<Word>& differences, std::size_t first) {
    const Word gap = differences[first] >> index_bits;
    std::size_t last = first + 1;
    while (last < differences.size() && (differences[last] >> index_bits) == gap) {
        ++last;
    }
    return last;
}

static GapStarts bounded_repeated_gaps(const std::vector<Word>& values) {
    const auto differences = sorted_differences(values);
    GapStarts gaps;
    for (std::size_t first = 0; first < differences.size();) {
        const std::size_t last = end_of_gap(differences, first);
        if (last - first >= 2) {
            auto& starts = gaps[differences[first] >> index_bits];
            for (std::size_t i = first; i < last; ++i) {
                starts.push_back(values[differences[i] & index_mask]);
            }
        }
        first = last;
    }
    return gaps;
}

static void list_partially_bounded_seeds(const std::vector<Word>& values) {
    const auto bounded = bounded_repeated_gaps(values);
    const Word max_gap = values.back() - values.front();
    std::size_t crossing_pairs = 0;
    std::size_t seeds = 0;
    for (Word upper = values.size() + 1; ; ++upper) {
        const Word cube = upper * upper * upper;
        if (cube > values.back() + max_gap) {
            break;
        }
        const auto first = std::lower_bound(values.begin(), values.end(), cube - max_gap);
        for (auto start = first; start != values.end(); ++start) {
            const auto found = bounded.find(cube - *start);
            if (found == bounded.end()) {
                continue;
            }
            ++crossing_pairs;
            const auto& starts = found->second;
            for (std::size_t i = 0; i < starts.size(); ++i) {
                for (std::size_t j = i + 1; j < starts.size(); ++j) {
                    std::cout << starts[j] - starts[i] << ' ' << *start - starts[i] << '\n';
                    ++seeds;
                }
            }
        }
    }
    std::cerr << "repeated_bounded_gaps=" << bounded.size() << " crossing_pairs=" << crossing_pairs
              << " seeds_before_deduplication=" << seeds << '\n';
}

static std::optional<Witness> search(const std::vector<Word>& values, bool list_seeds = false) {
    const std::size_t required_starts = list_seeds ? 2 : 3;
    const auto differences = sorted_differences(values);

    std::vector<std::vector<Word>> eligible(values.size());
    Word repeated_differences = 0;
    for (std::size_t first = 0; first < differences.size();) {
        const Word gap = differences[first] >> index_bits;
        const std::size_t last = end_of_gap(differences, first);
        if (last - first >= required_starts) {
            ++repeated_differences;
            for (std::size_t i = first; i < last; ++i) {
                eligible[differences[i] & index_mask].push_back(gap);
            }
        }
        first = last;
    }

    std::vector<Gaps> triples;
    for (Word lower = 0; lower < values.size(); ++lower) {
        const auto& gaps = eligible[lower];
        for (std::size_t i = 0; i < gaps.size(); ++i) {
            for (std::size_t j = i + 1; j < gaps.size(); ++j) {
                triples.push_back({gaps[i], gaps[j], values[lower]});
            }
        }
    }
    std::sort(triples.begin(), triples.end(), [](const Gaps& a, const Gaps& b) {
        return a.key() < b.key();
    });
    std::cerr << "pairs=" << differences.size() << " gaps_with_" << required_starts
              << "_pairs=" << repeated_differences
              << " eligible_triples=" << triples.size() << '\n';

    std::size_t max_multiplicity = 0;
    for (std::size_t first = 0; first < triples.size();) {
        std::size_t last = first + 1;
        while (last < triples.size() && triples[last].key() == triples[first].key()) {
            ++last;
        }
        max_multiplicity = std::max(max_multiplicity, last - first);
        if (list_seeds && last - first >= required_starts) {
            std::cout << triples[first].small << ' ' << triples[first].large << '\n';
        }
        for (std::size_t i = first; i + 2 < last; ++i) {
            for (std::size_t j = i + 1; j + 1 < last; ++j) {
                for (std::size_t k = j + 1; k < last; ++k) {
                    Witness witness;
                    std::array<Word, 9> flattened;
                    const std::array starts{triples[i].start, triples[j].start, triples[k].start};
                    for (std::size_t row = 0; row < 3; ++row) {
                        witness[row] = {starts[row], starts[row] + triples[first].small,
                                        starts[row] + triples[first].large};
                        std::copy(witness[row].begin(), witness[row].end(), flattened.begin() + 3 * row);
                    }
                    std::sort(flattened.begin(), flattened.end());
                    if (std::adjacent_find(flattened.begin(), flattened.end()) == flattened.end()) {
                        return witness;
                    }
                }
            }
        }
        first = last;
    }
    std::cerr << "max_eligible_triple_multiplicity=" << max_multiplicity << '\n';
    return std::nullopt;
}

int main(int argc, char** argv) {
    const bool list_seeds = argc == 3 && std::string(argv[1]) == "--seeds";
    const bool partial_seeds = argc == 3 && std::string(argv[1]) == "--partial-seeds";
    if (argc != 2 && !list_seeds && !partial_seeds) {
        std::cerr << "usage: search [--seeds|--partial-seeds] MAX_ROOT | --control\n";
        return 2;
    }
    if (std::string(argv[1]) == "--control") {
        if (!search({1, 2, 3, 4, 5, 6, 7, 8, 9}) || search({1, 2, 3, 4, 5, 6, 7, 8})) {
            std::cerr << "control failed\n";
            return 2;
        }
        std::cout << "positive and negative controls passed\n";
        return 0;
    }
    const Word limit = std::stoull(argv[argc - 1]);
    if (limit < 1 || limit > index_mask) {
        std::cerr << "root bound must be between 1 and 65535\n";
        return 2;
    }
    std::vector<Word> cubes;
    for (Word n = 1; n <= limit; ++n) {
        cubes.push_back(n * n * n);
    }
    if (partial_seeds) {
        list_partially_bounded_seeds(cubes);
        return 0;
    }
    const auto witness = search(cubes, list_seeds);
    if (!witness) {
        if (!list_seeds) {
            std::cout << "no square with all roots at most " << limit << '\n';
        }
        return 0;
    }
    auto& output = list_seeds ? std::cerr : std::cout;
    output << "witness square of cube values\n";
    for (std::size_t row = 0; row < 3; ++row) {
        for (std::size_t col = 0; col < 3; ++col) {
            output << (*witness)[(row + col) % 3][(row + 2 * col) % 3] << ' ';
        }
        output << '\n';
    }
}
