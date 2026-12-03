/* witness_fixed_sum_reps.c: all representations n = g^3 - h^3 (g > h >= 1) of 0 < n < 2^62, from the
   factorization of n.  The same criterion as diff_reps in witness_fixed_sum.py: a = g - h runs over the divisors
   of n with a^3 < n, m = n / a, and a solution exists iff 4m - a^2 = 3 t^2 with t > a, t = a (mod 2); then
   h = (t - a) / 2.  Loaded by witness_fixed_sum.py through ctypes (faster drop-in for diff_reps).

   Build: cc -O2 -shared -fPIC -o witness_fixed_sum_reps.so witness_fixed_sum_reps.c -lm */

#include <math.h>
#include <stdint.h>

static uint64_t isqrt64(uint64_t x) {
    uint64_t r = (uint64_t)sqrtl((long double)x);
    while (r > 0 && r * r > x) r--;
    while ((r + 1) * (r + 1) <= x) r++;
    return r;
}

static uint64_t N, A;
static int K, CAP, CNT;
static const uint64_t *P;
static const int *E;
static uint64_t *OUT;

static void test(uint64_t a) {
    if ((unsigned __int128)a * a * a >= N) return;
    uint64_t m = N / a, q = 4 * m - a * a; /* 4m <= 4N < 2^64; a^2 < m */
    if (q % 3) return;
    q /= 3;
    uint64_t t = isqrt64(q);
    if (t * t != q || t <= a || (t - a) % 2) return;
    uint64_t h = (t - a) / 2;
    if (h < 1) return;
    if (CNT < CAP) {
        OUT[2 * CNT] = h + a;
        OUT[2 * CNT + 1] = h;
    }
    CNT++;
}

static void walk(int i, uint64_t d) {
    if (i == K) {
        test(d);
        return;
    }
    uint64_t x = d;
    for (int j = 0; j <= E[i]; j++) {
        walk(i + 1, x);
        if (j < E[i]) {
            if (x > A / P[i]) return;
            x *= P[i];
        }
    }
}

/* Writes up to cap pairs (g, h) into out; returns the number of representations (may exceed cap), or -1. */
int reps(uint64_t n, int k, const uint64_t *p, const int *e, uint64_t *out, int cap) {
    if (n == 0 || n >= ((uint64_t)1 << 62)) return -1;
    uint64_t c = (uint64_t)cbrtl((long double)n);
    while (c > 0 && (unsigned __int128)c * c * c > n) c--;
    while ((unsigned __int128)(c + 1) * (c + 1) * (c + 1) <= n) c++;
    N = n, A = c, K = k, P = p, E = e, OUT = out, CAP = cap, CNT = 0;
    walk(0, 1);
    return CNT;
}
