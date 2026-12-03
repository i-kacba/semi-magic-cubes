/* witness_fixed_sum_band.c: taxicab sums for the crossing search beyond the 100000 census.

   Lists every sum S = u^3 + v^3 (1 <= u <= v <= NHI) that has at least two representations with all
   roots <= NHI, at least one of them with v > NLO, in increasing sum bands [L, R) covering
   NLO^3 < S <= 2 NHI^3.  So the crossings u^3 + v^3 = w^3 + z^3 with all four roots <= NHI and largest
   root > NLO are exactly the pairs of listed representations not both with roots <= NLO; NLO = 0
   lists the full census of roots <= NHI.  witness_fixed_sum.py --band-complete completes them.

   Method: for every u a pointer next[u] to its first v not yet emitted; a band emits the packed keys
   ((S - L) << 20) | u for all pairs with S < R (R - L < 2^44, u < 2^20), radix-sorts them on the
   sum bits (stable, so equal sums stay in increasing u), and reads off equal sums.

   Output (appended to OUT): one line "S k u1 v1 ... uk vk" per listed sum (u1 < u2 < ...), then per band
   "#band L R pairs sums equalities max_reps seconds" (equalities: pairs of representations, not both
   with roots <= NLO).  On restart the file is truncated after its last "#band" line and the run
   resumes at that R.  Stops between bands at MAX_SECONDS or when a STOP file exists (colon-separated
   list in WFS_STOP, default "STOP:../STOP").

   Build: cc -O2 -o witness_fixed_sum_band witness_fixed_sum_band.c -lm
   Run:   nice -n 19 ./witness_fixed_sum_band NLO NHI OUT [MAX_SECONDS] [TARGET_PAIRS]
   This is a finite computation, not a proof. */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

typedef unsigned __int128 u128;

static uint64_t *cube;
static uint32_t NLO, NHI;

static uint64_t icbrt64(uint64_t n) {
    if (n == 0) return 0;
    uint64_t x = (uint64_t)cbrtl((long double)n);
    while (x > 0 && (u128)x * x * x > n) x--;
    while ((u128)(x + 1) * (x + 1) * (x + 1) <= n) x++;
    return x;
}

static int stopped(void) {
    const char *spec = getenv("WFS_STOP");
    char buf[4096];
    snprintf(buf, sizeof buf, "%s", spec ? spec : "STOP:../STOP");
    for (char *p = strtok(buf, ":"); p; p = strtok(NULL, ":")) {
        struct stat st;
        if (stat(p, &st) == 0) return 1;
    }
    return 0;
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}

/* Stable LSD radix sort of a[0..n) on bits 20..63 (the sum offset); result returned (a or tmp). */
static uint64_t *radix_sum_bits(uint64_t *a, uint64_t *tmp, size_t n) {
    static size_t cnt[1 << 15];
    const int shifts[3] = {20, 35, 50};
    const int widths[3] = {15, 15, 14};
    for (int pass = 0; pass < 3; pass++) {
        int sh = shifts[pass];
        size_t nb = (size_t)1 << widths[pass], mask = nb - 1;
        memset(cnt, 0, nb * sizeof(size_t));
        for (size_t i = 0; i < n; i++) cnt[(a[i] >> sh) & mask]++;
        size_t sum = 0;
        for (size_t b = 0; b < nb; b++) {
            size_t c = cnt[b];
            cnt[b] = sum;
            sum += c;
        }
        for (size_t i = 0; i < n; i++) tmp[cnt[(a[i] >> sh) & mask]++] = a[i];
        uint64_t *t = a;
        a = tmp;
        tmp = t;
    }
    return a;
}

/* Resume point: R of the last "#band" line; the file is truncated just after that line. */
static uint64_t resume_point(const char *path, uint64_t start) {
    FILE *f = fopen(path, "r");
    if (!f) return start;
    char *line = NULL;
    size_t cap = 0;
    ssize_t len;
    long keep = 0;
    uint64_t L = start;
    while ((len = getline(&line, &cap, f)) > 0) {
        if (strncmp(line, "#band ", 6) == 0 && line[len - 1] == '\n') {
            unsigned long long l0, r0;
            if (sscanf(line + 6, "%llu %llu", &l0, &r0) == 2) {
                L = r0;
                keep = ftell(f);
            }
        }
    }
    free(line);
    fclose(f);
    if (truncate(path, keep) != 0) {
        perror("truncate");
        exit(1);
    }
    return L;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s NLO NHI OUT [MAX_SECONDS] [TARGET_PAIRS]\n", argv[0]);
        return 2;
    }
    NLO = (uint32_t)strtoul(argv[1], NULL, 10);
    NHI = (uint32_t)strtoul(argv[2], NULL, 10);
    const char *out_path = argv[3];
    double max_seconds = argc > 4 ? atof(argv[4]) : 0;
    size_t target = argc > 5 ? (size_t)strtoull(argv[5], NULL, 10) : ((size_t)1 << 24);
    if (NHI < 1 || NHI >= (1u << 20) || NLO >= NHI) {
        fprintf(stderr, "need 0 <= NLO < NHI < 2^20\n");
        return 2;
    }
    cube = malloc(((size_t)NHI + 2) * sizeof(uint64_t));
    uint32_t *next = malloc(((size_t)NHI + 2) * sizeof(uint32_t));
    for (uint64_t x = 0; x <= (uint64_t)NHI + 1; x++) cube[x] = x * x * x;
    const uint64_t end = 2 * cube[NHI] + 1; /* sums S < end */
    uint64_t L = resume_point(out_path, NLO ? cube[NLO] + 1 : 2);
    if (L >= end) {
        fprintf(stderr, "done: L = %llu >= end\n", (unsigned long long)L);
        return 0;
    }
    /* next[u]: least v >= u with u^3 + v^3 >= L, or NHI + 1 when there is none */
    for (uint64_t u = 1; u <= NHI; u++) {
        uint64_t v;
        if (2 * cube[u] >= L) v = u;
        else v = icbrt64(L - cube[u] - 1) + 1;
        if (v < u) v = u;
        next[u] = v > NHI ? NHI + 1 : (uint32_t)v;
    }
    uint32_t ulo = 1;
    while (ulo <= NHI && next[ulo] > NHI) ulo++;
    size_t cap = 2 * target;
    uint64_t *keys = malloc(cap * sizeof(uint64_t)), *tmp = malloc(cap * sizeof(uint64_t));
    if (!cube || !next || !keys || !tmp) {
        fprintf(stderr, "out of memory\n");
        return 1;
    }
    FILE *out = fopen(out_path, "a");
    if (!out) {
        perror(out_path);
        return 1;
    }
    uint64_t W = (uint64_t)1 << 32;
    const uint64_t WMAX = (uint64_t)1 << 44;
    double t_start = now();
    uint32_t us[64];
    uint64_t vs[64];
    while (L < end) {
        if (stopped()) {
            fprintf(stderr, "STOP file present\n");
            break;
        }
        if (max_seconds > 0 && now() - t_start > max_seconds) break;
        double t0 = now();
        uint64_t R = end - L > W ? L + W : end;
        size_t n = 0;
        for (uint64_t u = ulo; u <= NHI && 2 * cube[u] < R; u++) {
            uint64_t v = next[u], cu = cube[u];
            while (v <= NHI && cu + cube[v] < R) {
                if (n == cap) {
                    cap *= 2;
                    keys = realloc(keys, cap * sizeof(uint64_t));
                    tmp = realloc(tmp, cap * sizeof(uint64_t));
                    if (!keys || !tmp) {
                        fprintf(stderr, "out of memory\n");
                        return 1;
                    }
                }
                keys[n++] = ((cu + cube[v] - L) << 20) | u;
                v++;
            }
            next[u] = (uint32_t)v;
        }
        uint64_t *s = radix_sum_bits(keys, tmp, n);
        uint64_t sums = 0, equalities = 0, max_reps = 0;
        for (size_t i = 0; i < n;) {
            size_t j = i + 1;
            while (j < n && (s[j] >> 20) == (s[i] >> 20)) j++;
            if (j - i >= 2) {
                uint64_t S = L + (s[i] >> 20), k = j - i;
                if (k > 64) {
                    fprintf(stderr, "more than 64 representations of %llu\n", (unsigned long long)S);
                    return 1;
                }
                uint64_t small = 0;
                for (uint64_t t = 0; t < k; t++) {
                    us[t] = (uint32_t)(s[i + t] & 0xFFFFF);
                    vs[t] = icbrt64(S - cube[us[t]]);
                    if (cube[vs[t]] != S - cube[us[t]] || vs[t] < us[t] || vs[t] > NHI) {
                        fprintf(stderr, "bad representation %llu\n", (unsigned long long)S);
                        return 1;
                    }
                    small += vs[t] <= NLO;
                }
                if (small < k) {
                    sums++;
                    equalities += k * (k - 1) / 2 - small * (small - 1) / 2;
                    if (k > max_reps) max_reps = k;
                    fprintf(out, "%llu %llu", (unsigned long long)S, (unsigned long long)k);
                    for (uint64_t t = 0; t < k; t++)
                        fprintf(out, " %u %llu", us[t], (unsigned long long)vs[t]);
                    fputc('\n', out);
                }
            }
            i = j;
        }
        fprintf(out, "#band %llu %llu %zu %llu %llu %llu %.1f\n", (unsigned long long)L, (unsigned long long)R, n,
                (unsigned long long)sums, (unsigned long long)equalities, (unsigned long long)max_reps, now() - t0);
        fflush(out);
        fsync(fileno(out));
        L = R;
        while (ulo <= NHI && next[ulo] > NHI) ulo++;
        /* next width: aim at `target` pairs per band */
        uint64_t nn = n < 1024 ? 1024 : n;
        long double w = (long double)W * target / nn;
        if (w > 2.0L * W) w = 2.0L * W;
        W = w > WMAX ? WMAX : (w < 1024 ? 1024 : (uint64_t)w);
    }
    fclose(out);
    fprintf(stderr, "stopped at L = %llu (end %llu), %.1f s\n", (unsigned long long)L, (unsigned long long)end,
            now() - t_start);
    return 0;
}
