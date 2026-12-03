#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
using Int = std::int64_t;
constexpr int height = 19100;

Int mod(Int a, Int p) {
    a %= p;
    return a < 0 ? a + p : a;
}

Int power(Int a, Int n, Int p) {
    Int result = 1;
    while (n > 0) {
        if (n % 2 == 1) result = result * a % p;
        a = a * a % p;
        n /= 2;
    }
    return result;
}

bool prime(Int p) {
    for (Int d = 2; d * d <= p; ++d) {
        if (p % d == 0) return false;
    }
    return true;
}

Int nextPrime(Int start) {
    Int p = start + mod(1 - start, 3);
    for (; ; p += 3) {
        if (prime(p) && power(3, (p - 1) / 3, p) != 1) return p;
    }
}

struct Point {
    Int x = 0;
    Int y = 0;
    bool infinity = true;
};

Point step(Point point, Int p) {
    const Point base{3, 6, false};
    if (point.infinity) return base;
    if (point.x == 3 && mod(point.y + 6, p) == 0) return {};
    const auto slope = point.x == 3
        ? 27 * power(12, p - 2, p) % p
        : mod(point.y - 6, p) * power(mod(point.x - 3, p), p - 2, p) % p;
    const auto x = mod(slope * slope - point.x - 3, p);
    return {x, mod(slope * (3 - x) - 6, p), false};
}

struct Orbit {
    Int p;
    std::vector<int> readings;
};

Orbit orbit(Int p, const std::vector<int>& indices) {
    std::vector<int> signedReadings(2 * height + 1, -1);
    Point point;
    const auto inv3 = power(3, p - 2, p);
    for (int n = 1; n <= height; ++n) {
        point = step(point, p);
        if (!point.infinity) {
            signedReadings[n + height] = static_cast<int>(mod(point.y - 3, p) * inv3 % p);
            signedReadings[height - n] = static_cast<int>(mod(-point.y - 3, p) * inv3 % p);
        }
    }
    Orbit result{p, {}};
    for (const int n : indices) result.readings.push_back(signedReadings[height + n]);
    return result;
}

struct Equation {
    Int coefficient;
    Int rhs;
};

Equation equation(int kind, Int u, Int v, Int p) {
    if (kind == 2) {
        const auto diff = mod(1 - v, p);
        return {mod(1 - u * v, p), diff * diff % p};
    }
    const auto product = mod(1 - u, p) * mod(1 - v, p) % p;
    return {mod(2 - u - v - kind * product, p), product};
}

bool passes(const Orbit& orbit, int kind, int i, int j, int k) {
    const auto u = orbit.readings[i], v = orbit.readings[j], w = orbit.readings[k];
    if (u < 0 || v < 0 || w < 0) return false;
    const auto eq = equation(kind, u, v, orbit.p);
    return mod((1 - w) * eq.coefficient, orbit.p) == eq.rhs;
}
}

int main() {
    std::vector<int> indices;
    for (int n = -height; n <= height; ++n) {
        if (mod(n, 3) == 1 && n != 1) indices.push_back(n);
    }
    const auto first = orbit(nextPrime(1000000), indices);
    const auto second = orbit(nextPrime(100000000), indices);
    const auto third = orbit(nextPrime(200000000), indices);
    const int size = static_cast<int>(indices.size());
    std::vector<int> firstWithValue(first.p, -1), nextWithValue(size, -1);
    for (int k = 0; k < size; ++k) {
        const auto w = first.readings[k];
        if (w >= 0) {
            nextWithValue[k] = firstWithValue[w];
            firstWithValue[w] = k;
        }
    }
    std::vector<Int> inverses(first.p, 0);
    inverses[1] = 1;
    for (Int i = 2; i < first.p; ++i) {
        inverses[i] = first.p - first.p / i * inverses[first.p % i] % first.p;
    }
    std::cout << "signed_box=" << height << " eligible_indices=" << size
              << " primes=" << first.p << ',' << second.p << ',' << third.p << std::endl;
    for (const auto* data : {&first, &second, &third}) {
        int poles = 0, infinities = 0;
        for (const auto read : data->readings) {
            poles += read == 1;
            infinities += read < 0;
        }
        std::cout << "p=" << data->p << " poles=" << poles << " infinities=" << infinities << std::endl;
    }
    for (int kind = 0; kind < 3; ++kind) {
        std::array<Int, 3> pairCount{}, tripleCount{};
        Int degenerate = 0;
        for (int i = 0; i < size; ++i) {
            const auto u = first.readings[i];
            if (u < 0) continue;
            for (int j = kind == 2 ? 0 : i + 1; j < size; ++j) {
                if (i == j) continue;
                const auto v = first.readings[j];
                if (v < 0) continue;
                const auto eq = equation(kind, u, v, first.p);
                std::array<bool, 3> any{};
                auto test = [&](int k) {
                    if (first.readings[k] < 0) return;
                    any[0] = true;
                    ++tripleCount[0];
                    if (!passes(second, kind, i, j, k)) return;
                    any[1] = true;
                    ++tripleCount[1];
                    if (!passes(third, kind, i, j, k)) return;
                    any[2] = true;
                    ++tripleCount[2];
                    std::cout << "survivor " << kind << ' ' << indices[i] << ' '
                              << indices[j] << ' ' << indices[k] << '\n';
                };
                if (eq.coefficient != 0) {
                    const auto w = mod(1 - eq.rhs * inverses[eq.coefficient], first.p);
                    for (int k = firstWithValue[w]; k >= 0; k = nextWithValue[k]) test(k);
                } else if (eq.rhs == 0) {
                    ++degenerate;
                    for (int k = 0; k < size; ++k) test(k);
                }
                for (int stage = 0; stage < 3; ++stage) pairCount[stage] += any[stage];
            }
        }
        std::cout << "surface=" << kind << " degenerate=" << degenerate
                  << " pairs=" << pairCount[0] << ',' << pairCount[1] << ',' << pairCount[2]
                  << " triples=" << tripleCount[0] << ',' << tripleCount[1] << ','
                  << tripleCount[2] << std::endl;
    }
}
