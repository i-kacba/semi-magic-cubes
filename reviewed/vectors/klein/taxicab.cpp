#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

struct Pair {
    std::int64_t sum;
    int a, b;
};

int main(int argc, char** argv) {
    int bound = argc == 2 ? std::atoi(argv[1]) : 1000;
    if (bound < 1 || bound > 8000) {
        return 2;
    }
    std::vector<std::int64_t> cubes(bound + 1);
    for (std::int64_t i = 1; i <= bound; ++i) {
        cubes[i] = i*i*i;
    }
    std::vector<Pair> pairs;
    pairs.reserve(std::size_t(bound)*(bound+1)/2);
    for (int a = 1; a <= bound; ++a) {
        for (int b = a; b <= bound; ++b) {
            pairs.push_back({cubes[a]+cubes[b], a, b});
        }
    }
    std::sort(pairs.begin(), pairs.end(),
              [](const Pair& a, const Pair& b) { return a.sum < b.sum; });
    std::cout << "bound " << bound << " pairs " << pairs.size() << "\n";
    for (auto begin = pairs.begin(); begin != pairs.end();) {
        auto after = begin+1;
        while (after != pairs.end() && after->sum == begin->sum) {
            ++after;
        }
        if (after-begin > 1) {
            std::cout << begin->sum;
            for (auto i = begin; i != after; ++i) {
                std::cout << " " << i->a << " " << i->b;
            }
            std::cout << "\n";
        }
        begin = after;
    }
}
