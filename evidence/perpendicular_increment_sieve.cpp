// Enumerate positive distinct additive four-cube rectangles whose two
// root increments at the upper corner are at most K.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using i64 = std::int64_t;
using i128 = __int128_t;

constexpr i64 gap_limit = 10'000'000'000'000;
constexpr i64 square_modulus = 64 * 63 * 65;
using Factors = std::vector<std::pair<i64, int>>;

i64 isqrt(i64 n) {
    if (n == 0) {
        return 0;
    }
    i64 root = i64{1} << ((std::bit_width(static_cast<std::uint64_t>(n)) + 1) / 2);
    while (true) {
        const i64 next = (root + n / root) / 2;
        if (next >= root) {
            return root;
        }
        root = next;
    }
}

std::vector<std::uint16_t> odd_factor_table(i64 limit) {
    std::vector<std::uint16_t> factors(limit / 2 + 1);
    for (i64 p = 3; p * p <= limit; p += 2) {
        if (factors[p / 2] != 0) {
            continue;
        }
        for (i64 k = p * p; k <= limit; k += 2 * p) {
            if (factors[k / 2] == 0) {
                factors[k / 2] = p;
            }
        }
    }
    return factors;
}

void add_factors(i64 n, const std::vector<std::uint16_t>& table, Factors& factors) {
    while (n > 1) {
        i64 p = n % 2 == 0 ? 2 : table[n / 2];
        if (p == 0) {
            p = n;
        }
        int exponent = 0;
        do {
            ++exponent;
            n /= p;
        } while (n % p == 0);
        auto found = std::find_if(factors.begin(), factors.end(),
                                  [p](const auto& term) { return term.first == p; });
        if (found == factors.end()) {
            factors.emplace_back(p, exponent);
        } else {
            found->second += exponent;
        }
    }
}

template <typename Visit>
void visit_divisors(const Factors& factors, std::size_t index, i64 divisor, i64 upper,
                    const Visit& visit) {
    if (index == factors.size()) {
        visit(divisor);
        return;
    }
    const auto [prime, exponent] = factors[index];
    for (int power = 0; power <= exponent && divisor <= upper; ++power) {
        visit_divisors(factors, index + 1, divisor, upper, visit);
        if (power < exponent) {
            divisor *= prime;
        }
    }
}

i128 cube(i64 root) {
    return i128{root} * root * root;
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) {
        throw std::invalid_argument("usage: perpendicular_increment_sieve K [checked_gap]");
    }
    const i64 limit = std::stoll(argv[1]);
    const i64 checked_gap = argc == 3 ? std::stoll(argv[2]) : gap_limit;
    if (limit < 1 || limit > 10'000 || checked_gap < 0 || checked_gap > gap_limit) {
        throw std::invalid_argument("require 1 <= K <= 10000 and 0 <= checked_gap <= 10^13");
    }

    // Let u<w be the two upper steps, l=w-u, m=6t, and z=a+d.
    // For fixed (t,l), all upper bounds below use the largest possible
    // (u,w)=(K-l,K). Each test only gets harder as l increases.
    auto z_upper = [limit](i64 m, i64 l) {
        return (4 * (limit-l) * limit + 2 * m * (2 * limit-l) - 1) / m;
    };
    auto z_lower = [limit, checked_gap](i64 m, i64 l) {
        const i64 gap_lower = isqrt(4 * checked_gap / (3 * (limit-l+m))) + l - m + 1;
        return std::max(l + m + 4, gap_lower);
    };
    std::vector<i64> last_difference((limit-1) / 2 + 1);
    i64 largest_factor_input = 1;
    for (i64 t = 1; t < static_cast<i64>(last_difference.size()); ++t) {
        const i64 m = 6 * t;
        for (i64 l = 1; l < limit; ++l) {
            if (m*m*m >= 3 * (limit-l) * limit * (2*m + 2*limit-l)
                || z_lower(m, l) > z_upper(m, l)) {
                break;
            }
            last_difference[t] = l;
        }
        if (last_difference[t] != 0) {
            const i64 l = last_difference[t];
            largest_factor_input = std::max({largest_factor_input, 3*t, l*l + 12*t*t});
        }
    }
    const auto factors = odd_factor_table(largest_factor_input);

    std::array<bool, square_modulus> square_residue{};
    for (i64 r = 0; r < square_modulus; ++r) {
        square_residue[r*r % square_modulus] = true;
    }

    i64 parameter_pairs = 0;
    i64 tested_divisors = 0;
    i64 rectangles = 0;
    for (i64 t = 1; t < static_cast<i64>(last_difference.size()); ++t) {
        if (last_difference[t] == 0) {
            continue;
        }
        const i64 m = 6 * t;
        Factors multiplier_factors;
        add_factors(3*t, factors, multiplier_factors);
        Factors divisor_factors;
        for (i64 l = 1; l <= last_difference[t]; ++l) {
            ++parameter_pairs;
            const i64 q = l*l + 12*t*t;
            const i64 n = 3*t*q;
            const i64 lower = z_lower(m, l);
            const i64 upper = z_upper(m, l);
            divisor_factors = multiplier_factors;
            add_factors(q, factors, divisor_factors);
            visit_divisors(divisor_factors, 0, 1, upper, [&](i64 z) {
                if (z < lower) {
                    return;
                }
                ++tested_divisors;
                const i64 square = l*l + m*m + m*z + 2*(n/z);
                const i64 max_span = 2*limit - l + m;
                if (square > max_span*max_span || !square_residue[square % square_modulus]) {
                    return;
                }
                const i64 span = isqrt(square);
                if (span*span != square || span <= l+m || (span-l-m) % 2 != 0
                    || z <= span || (z-span) % 2 != 0) {
                    return;
                }
                const i64 u = (span-l-m) / 2;
                const i64 a = (z-span) / 2;
                const i64 b = a + u + m;
                const i64 c = b + l;
                const i64 d = a + span;
                const i128 gap = cube(b) - cube(a);
                if (gap != cube(d) - cube(c)) {
                    throw std::logic_error("failed rectangle identity");
                }
                if (gap > checked_gap) {
                    ++rectangles;
                    std::cout << a << ' ' << b << ' ' << c << ' ' << d << '\n';
                }
            });
        }
    }
    std::cerr << "K " << limit << ", checked gap " << checked_gap
              << ", largest factor input " << largest_factor_input << ", parameter pairs "
              << parameter_pairs << ", tested divisors " << tested_divisors
              << ", rectangles " << rectangles << '\n';
}
