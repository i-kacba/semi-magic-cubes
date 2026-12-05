// Pair lookup for the exact Cayley product sieve.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::uint64_t;

Word power(Word x, Word n, Word p) {
    Word result = 1;
    while (n > 0) {
        if (n & 1) result = result * x % p;
        x = x * x % p;
        n >>= 1;
    }
    return result;
}

std::size_t hash_index(Word x, std::size_t mask) {
    return ((x * 0x9e3779b97f4a7c15ULL) >> 40) & mask;
}

struct Entry {
    Word key = 0;
    int index = -1;
};

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Word p, q;
    int size;
    while (std::cin >> p >> q >> size) {
        assert(p < (1ULL << 32) && q < (1ULL << 32));
        std::vector<Word> first(size), second(size);
        std::size_t slots = 1;
        while (slots < 4 * static_cast<std::size_t>(size)) slots *= 2;
        std::vector<Entry> inverse(slots);
        const std::size_t mask = slots - 1;
        for (int i = 0; i < size; ++i) {
            if (!(std::cin >> first[i] >> second[i])) return 1;
            const Word v = power(first[i], p - 2, p);
            assert(v != 0);
            std::size_t bucket = hash_index(v, mask);
            while (inverse[bucket].key != 0) {
                assert(inverse[bucket].key != v);
                bucket = (bucket + 1) & mask;
            }
            inverse[bucket] = {v, i};
        }
        // With positive operands less than p², the reciprocal quotient is at
        // most one below the exact quotient. Correct the residual once.
        const Word reciprocal = UINT64_MAX / p;
        int first_count = 0;
        std::vector<int> survivors;
        for (int i = 0; i < size; ++i) {
            for (int j = i + 1; j < size; ++j) {
                const Word product = first[i] * first[j];
                const Word quotient = (__uint128_t(product) * reciprocal) >> 64;
                Word v = product - quotient * p;
                if (v >= p) v -= p;
                std::size_t bucket = hash_index(v, mask);
                while (inverse[bucket].key != 0 && inverse[bucket].key != v)
                    bucket = (bucket + 1) & mask;
                const int h = inverse[bucket].index;
                if (h <= j) continue;
                ++first_count;
                if (second[i] * second[j] % q * second[h] % q == 1) {
                    survivors.push_back(i);
                    survivors.push_back(j);
                    survivors.push_back(h);
                }
            }
        }
        std::cout << first_count;
        for (const int index : survivors) std::cout << ' ' << index;
        std::cout << std::endl;
    }
}
