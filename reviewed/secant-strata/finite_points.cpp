#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>

using Grid = std::array<int, 9>;
using Mark = std::array<int, 2>;

struct Counts {
    std::uint64_t total = 0;
    Grid first{};
};

int det(const Mark &a, const Mark &b, const Mark &c) {
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
}

bool same_mark(const Mark &a, const Mark &b, int p) {
    return (a[0]-b[0]) % p == 0 && (a[1]-b[1]) % p == 0;
}

bool tangent(const Mark &a, const Mark &b, int p) {
    std::int64_t derivative = -std::int64_t(a[0])*a[0]*(b[0]-a[0])
                             + std::int64_t(a[1])*a[1]*(b[1]-a[1]);
    return derivative % p == 0;
}

bool secant(Mark a, Mark b, Mark c, int p, bool genuine) {
    if (det(a,b,c) % p != 0)
        return false;
    if (!genuine)
        return true;
    // A nondegenerate grid has at most one pair of coincident signed marks.
    if (same_mark(a,b,p))
        return tangent(a,c,p);
    if (same_mark(a,c,p))
        return tangent(a,b,p);
    if (same_mark(b,c,p))
        return tangent(b,a,p);
    return true;
}

int secants(const Grid &g, int p, bool genuine) {
    int mask = 0;
    int offset = 0;
    for (int axis = 0; axis < 2; ++axis) {
        for (int r = 0; r < 3; ++r) {
            for (int s = r + 1; s < 3; ++s) {
                std::array<Mark, 3> m{};
                for (int i = 0; i < 3; ++i) {
                    m[i] = axis == 0 ? Mark{g[3*r+i], g[3*s+i]}
                                      : Mark{g[3*i+r], g[3*i+s]};
                }
                for (int i = 0; i < 3; ++i) {
                    Mark inverse{-m[i][1], -m[i][0]};
                    if (secant(m[(i+1)%3], m[(i+2)%3], inverse, p, genuine))
                        mask |= 1 << (offset+i);
                }
                if (secant(m[0], m[1], m[2], p, genuine))
                    mask |= 1 << (offset+3);
                offset += 4;
            }
        }
    }
    return mask;
}

void roots(const Grid &cubes, Grid &grid, int place, int p,
           const std::vector<std::vector<int>> &cube_roots, std::map<int, Counts> &out, bool genuine) {
    if (place == 9) {
        int mask = secants(grid, p, genuine);
        int gaps = 0;
        for (int i = 0; i < 24; i += 4)
            gaps += (mask >> i & 15) != 0;
        if (gaps >= 3) {
            auto &count = out[mask];
            if (count.total++ == 0)
                count.first = grid;
        }
        return;
    }
    for (int x : cube_roots[cubes[place]]) {
        grid[place] = x;
        roots(cubes, grid, place+1, p, cube_roots, out, genuine);
    }
}

int main(int argc, char **argv) {
    if (argc != 2 && argc != 3)
        return 2;
    int p = std::atoi(argv[1]);
    bool genuine = argc == 3;
    std::vector<std::vector<int>> cube_roots(p);
    for (int x = 1; x < p; ++x)
        cube_roots[x*x*x % p].push_back(x);
    std::vector<int> nonzero_cubes;
    for (int c = 1; c < p; ++c)
        if (!cube_roots[c].empty())
            nonzero_cubes.push_back(c);
    auto norm = [p](int n) { return (n+p) % p; };
    std::map<int, Counts> out;
    Grid grid{};
    grid[0] = 1;
    for (int b : nonzero_cubes) {
        for (int c : nonzero_cubes) {
            if (b == 1 || c == 1 || c == b)
                continue;
            for (int d : nonzero_cubes) {
                if (d == 1 || d == b || d == c)
                    continue;
                int e = norm(d+b-1);
                int f = norm(d+c-1);
                if (cube_roots[e].empty() || cube_roots[f].empty())
                    continue;
                for (int g : nonzero_cubes) {
                    int h = norm(g+b-1);
                    int i = norm(g+c-1);
                    if (cube_roots[h].empty() || cube_roots[i].empty())
                        continue;
                    Grid cubes{1, b, c, d, e, f, g, h, i};
                    Grid sorted = cubes;
                    std::sort(sorted.begin(), sorted.end());
                    if (std::adjacent_find(sorted.begin(), sorted.end()) != sorted.end())
                        continue;
                    roots(cubes, grid, 1, p, cube_roots, out, genuine);
                }
            }
        }
    }
    for (const auto &[mask, count] : out) {
        std::cout << mask << ' ' << count.total;
        for (int x : count.first)
            std::cout << ' ' << x;
        std::cout << '\n';
    }
}
