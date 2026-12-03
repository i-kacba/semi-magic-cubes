#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>

using Integer = std::int64_t;

Integer sextic_class(Integer value, const std::vector<Integer>& powers) {
    for (const Integer power : powers) {
        if (power > std::abs(value)) {
            break;
        }
        while (value % power == 0) {
            value /= power;
        }
    }
    return value;
}

template <class Visit>
void shapes(int bound, const std::vector<Integer>& powers, Visit visit) {
    std::vector<Integer> cubes(bound + 1);
    for (Integer root = 1; root <= bound; ++root) {
        cubes[root] = root * root * root;
    }
    for (int a = 1; a <= bound; ++a) {
        for (int b = a; b <= bound; ++b) {
            int common = std::gcd(a, b);
            Integer sum = cubes[a] + cubes[b];
            Integer product = 4 * cubes[a] * cubes[b];
            for (int c = b; c <= bound; ++c) {
                if (common > 1 && std::gcd(common, c) > 1) {
                    continue;
                }
                Integer difference = sum - cubes[c];
                Integer D = difference * difference - product;
                if (D == 0) {
                    std::abort();
                }
                visit(a, b, c, sextic_class(D, powers), D);
            }
        }
    }
}

int main(int argc, char** argv) {
    int bound = argc == 2 ? std::atoi(argv[1]) : 75;
    if (bound < 1 || bound > 1000) {
        return 2;
    }
    // |D| <= 3*bound^6, so a prime with p^6 <= |D| is < 2*bound.
    std::vector<bool> prime(2 * bound + 1, true);
    std::vector<Integer> powers;
    for (Integer p = 2; p <= 2 * bound; ++p) {
        if (prime[p]) {
            powers.push_back(p*p*p*p*p*p);
            for (Integer m = p*p; m <= 2 * bound; m += p) {
                prime[m] = false;
            }
        }
    }
    std::vector<Integer> keys;
    Integer total = Integer(bound) * (bound + 1) * (bound + 2) / 6;
    keys.reserve(total * 9 / 10 + bound * bound);
    shapes(bound, powers, [&](int, int, int, Integer key, Integer) {
        keys.push_back(key);
    });
    std::sort(keys.begin(), keys.end());
    std::map<int, std::size_t> counts;
    std::map<Integer, int> high;
    int maximum = 0;
    for (auto at = keys.begin(); at != keys.end();) {
        auto after = std::upper_bound(at, keys.end(), *at);
        int size = after - at;
        ++counts[size];
        maximum = std::max(maximum, size);
        if (size >= 6) {
            high[*at] = size;
        }
        at = after;
    }
    if (high.empty()) {
        for (auto at = keys.begin(); at != keys.end();) {
            auto after = std::upper_bound(at, keys.end(), *at);
            if (after - at == maximum) {
                high[*at] = maximum;
            }
            at = after;
        }
    }
    std::cout << "bound " << bound << " shapes " << keys.size() << "\n";
    for (auto [multiplicity, classes] : counts) {
        std::cout << "count " << multiplicity << " " << classes << "\n";
    }
    std::vector<Integer>().swap(keys);
    shapes(bound, powers, [&](int a, int b, int c, Integer key, Integer D) {
        if (high.contains(key) || key == 111524) {
            std::cout << "shape " << key << " " << a << " " << b << " " << c << " " << D << "\n";
        }
    });
}
