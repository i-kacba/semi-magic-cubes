#!/usr/bin/env python3
"""Upper bounds for the geometric Mordell-Weil rank of Y^3 - X^3 = D(s) Z^3 over Qbar(s) from point counts.

S is the smooth surface Y^3 - X^3 = D(s) Z^3 in P^2 x P^1 (deg D = 3 chi, D squarefree): an elliptic
surface with deg D fibers of type IV (the lines Y = zeta^j X), a smooth fiber at infinity, Euler number
12 chi and b2 = 12 chi - 2.  Shioda-Tate: rho = 2 + 2 deg D + rank E(Kbar(s)).  The known classes are O, the
fiber, the 2 deg D non-identity fiber components, and the sections M0, M1, zeta M0, zeta M1 (M0, M1 in
E(Q(s)) and Z-independent, hence Z[zeta]-independent); they span 2 + 2 deg D + 4 dimensions.

For a prime p = 1 (mod 3) with D squarefree of degree deg D mod p (good reduction of S) the script counts
#S(F_q) for q = p, ..., p^m, m = (b2 - known)/2, over F_q = F_p[t]/(f) with vectorized arithmetic; the
cube class of v in F_q* is the cube class of its norm in F_p*.  Tr(Frob_q | H^2) = #S(F_q) - 1 - q^2; the
known span contributes q (2 + 2 n0(q) + 4) (n0 = roots of D in F_q; all components and sections are
F_q-rational since zeta is in F_p).  Newton's identities give the characteristic polynomial P of Frobenius
on the complement (degree b2 - known); its functional equation x^n P(p^2/x) = p^n P(x) has sign + because
the complement is a Q(zeta)-space on which Frobenius is Q(zeta)-linear (det = |det over Q(zeta)|^2 > 0).

The certificate used (`certify`): if P(p) != 0, then rank E(F_p(s)) = 4.  The Frobenius-fixed part of
NS(S_Fpbar) (x) Q embeds, equivariantly, in the generalized eigenspace of the eigenvalue p of Frobenius on
H^2 (cycle class map; Frobenius acts on NS through a finite group), and the four known sections already
account for the eigenvalue p outside P.  Reduction modulo a good prime maps E(Q(zeta)(s)) to E(F_p(s))
injectively modulo torsion: specialization NS(S_Qbar) -> NS(S_Fpbar) is an injective isometry, it maps the
trivial lattice onto the trivial lattice (same fiber configuration), and classes fixed by Gal(Qbar/Q(zeta))
go to Frobenius-fixed classes because p splits in Q(zeta).  So rank E(Q(zeta)(s)) <= 4, hence
E(Q(zeta)(s)) (x) Q = Q(zeta) M0 + Q(zeta) M1, and complex conjugation fixes exactly Q M0 + Q M1:
rank E(Q(s)) = 2.  No specialization at a point s0 of the base and no Tate conjecture is used.

`rho_bound` (known + all roots of P of the form p * root of unity, with multiplicity) bounds rho(S_Qbar) <=
rho(S_Fpbar); it is recorded for information (bound 24 means rank E(Qbar(s)) = 4).

This is a computation, not a proof: it relies on Shioda-Tate, the Lefschetz trace formula, the
Frobenius-equivariance of the cycle class map, the specialization of Neron-Severi groups at good
reduction, and on the point counts (checked against an independent count on the K3 fiber mu = 3/4, and
by the Weil bounds of every polynomial P).

Run:  /tmp/wss-venv/bin/python -B witness_search_ns_rank.py --k3-check
      /tmp/wss-venv/bin/python -B witness_search_ns_rank.py --line-height 8 --out witness_search_ns_rank.lines_h8.jsonl
"""

import argparse
import json
import time
from fractions import Fraction

import numpy as np
import cypari2

pari = cypari2.Pari()
CHUNK = 1 << 21
CYCLO = [m for m in range(1, 61) if int(pari.eulerphi(m)) <= 10]


class Field:
    """F_q = F_p[t]/(f), elements as int64 rows of k coefficients."""

    def __init__(self, p, k):
        self.p, self.k, self.q = p, k, p ** k
        if k == 1:
            self.flow = np.zeros(1, dtype=np.int64)
        else:
            f = pari.ffinit(p, k, "t")
            self.flow = np.array([int(pari.lift(pari.polcoef(f, i, "t"))) for i in range(k)], dtype=np.int64)
            assert int(pari.lift(pari.polcoef(f, k, "t"))) == 1
        rows, cur = [], self.const(1)
        th_p = self.pow(self.theta(), p) if k > 1 else self.const(1)
        for _ in range(k):
            rows.append(cur[0])
            cur = self.mul(cur, th_p)
        self.frob = np.array(rows, dtype=np.int64)  # row j = (t^j)^p
        g = int(pari.znprimroot(p))
        w = pow(g, (p - 1) // 3, p)
        self.cls = np.full(p, -1, dtype=np.int64)
        for c in range(1, p):
            e = pow(c, (p - 1) // 3, p)
            self.cls[c] = 0 if e == 1 else (1 if e == w else 2)

    def const(self, c):
        v = np.zeros((1, self.k), dtype=np.int64)
        v[0, 0] = c % self.p
        return v

    def theta(self):
        v = np.zeros((1, self.k), dtype=np.int64)
        v[0, 1 % self.k] = 1
        return v

    def mul(self, A, B):
        k, p = self.k, self.p
        C = np.zeros((A.shape[0], 2 * k - 1), dtype=np.int64)
        for i in range(k):
            C[:, i:i + k] += A[:, i:i + 1] * B
        C %= p
        for d in range(2 * k - 2, k - 1, -1):
            C[:, d - k:d] -= C[:, d:d + 1] * self.flow[None, :]
            C[:, d - k:d] %= p
        return C[:, :k]

    def pow(self, A, e):
        R = np.zeros_like(A)
        R[:, 0] = 1
        while e:
            if e & 1:
                R = self.mul(R, A)
            A = self.mul(A, A)
            e >>= 1
        return R

    def norm_class(self, V):
        """Cube class (0, 1, 2) of the norm of each row of V; -1 for zero."""
        W, P = V, V
        for _ in range(self.k - 1):
            W = (W @ self.frob) % self.p
            P = self.mul(P, W)
        return self.cls[P[:, 0]]

    def elements(self, start, stop):
        idx = np.arange(start, stop, dtype=np.int64)
        return np.stack([(idx // self.p ** i) % self.p for i in range(self.k)], axis=1)

    def rep(self, c):
        """An element of F_q in cube class c."""
        if c == 0:
            return self.const(1)
        for j in range(1, self.q):
            v = self.elements(j, j + 1)
            if self.norm_class(v)[0] == 1:
                return v if c == 1 else self.mul(v, v)
        raise ValueError("no non-cube")


def naff_brute(F):
    """Affine points of Y^3 - X^3 = c over F_q for c in cube class 0, 1, 2 (direct count)."""
    p, q = F.p, F.q
    naff = []
    for c in range(3):
        r = F.rep(c)
        tot = 0
        for a in range(0, q, CHUNK):
            X = F.elements(a, min(q, a + CHUNK))
            V = (F.mul(F.mul(X, X), X) + r) % p
            zero = ~V.any(axis=1)
            cl = F.norm_class(V)
            tot += int(zero.sum()) + 3 * int(((cl == 0) & ~zero).sum())
        naff.append(tot)
    return naff


def naff_jacobi(F):
    """The same counts from the Jacobi sum: with chi(v) = zeta^class(v) (class of the norm, so chi is the
    lift of the cubic character chi_p of F_p), N_aff(c) = q - 2 + 2 Re(conj(chi(c)) J_q), J_q = J(chi, chi),
    and Hasse-Davenport gives J_q = -(-J_p)^k.  Elements of Z[zeta] are pairs (A, B) = A + B zeta."""
    p, k, q = F.p, F.k, F.q
    A = B = 0
    for t in range(2, p):  # chi_p(t) chi_p(1 - t), zero at t = 0, 1
        e = (int(F.cls[t]) + int(F.cls[(1 - t) % p])) % 3
        if e == 0:
            A += 1
        elif e == 1:
            B += 1
        else:  # zeta^2 = -1 - zeta
            A -= 1
            B -= 1

    def zmul(x, y):  # (a + b z)(c + d z), z^2 = -1 - z
        a, b = x
        c, d = y
        return (a * c - b * d, a * d + b * c - b * d)

    m = (1, 0)
    for _ in range(k):
        m = zmul(m, (-A, -B))
    JA, JB = -m[0], -m[1]
    two_re = [2 * JA - JB, 2 * JB - JA, -JA - JB]  # 2 Re(conj(zeta^j) J) for j = 0, 1, 2
    return [q - 2 + two_re[j] for j in range(3)]


C_SOURCE = r"""
#include <stdio.h>
#include <stdint.h>
typedef int64_t i64;
static i64 flow[K], dc[DEG + 1], frob[K][K];
static int cls[P];
static inline void mul(const i64 *a, const i64 *b, i64 *out) {
    i64 c[2 * K - 1] = {0};
    for (int i = 0; i < K; i++) for (int j = 0; j < K; j++) c[i + j] += a[i] * b[j];
    for (int d = 2 * K - 2; d >= K; d--) {
        i64 t = c[d] % P;
        for (int j = 0; j < K; j++) c[d - K + j] += (P - flow[j]) * t;
    }
    for (int i = 0; i < K; i++) out[i] = c[i] % P;
}
static inline void fr(const i64 *a, i64 *out) {
    for (int j = 0; j < K; j++) out[j] = 0;
    for (int i = 0; i < K; i++) for (int j = 0; j < K; j++) out[j] += a[i] * frob[i][j];
    for (int j = 0; j < K; j++) out[j] %= P;
}
static inline i64 idx(const i64 *a) { i64 r = 0; for (int i = K - 1; i >= 0; i--) r = r * P + a[i]; return r; }
int main(void) {
    for (int i = 0; i < K; i++) if (scanf("%lld", (long long *)&flow[i]) != 1) return 1;
    for (int i = 0; i <= DEG; i++) if (scanf("%lld", (long long *)&dc[i]) != 1) return 1;
    for (int i = 0; i < K; i++) for (int j = 0; j < K; j++) if (scanf("%lld", (long long *)&frob[i][j]) != 1) return 1;
    for (int i = 0; i < P; i++) if (scanf("%d", &cls[i]) != 1) return 1;
    i64 q = 1; for (int i = 0; i < K; i++) q *= P;
    i64 s[K] = {0}, n0 = 0, hist[3] = {0, 0, 0};
    for (i64 n = 0; n < q; n++) {
        if (n) { int i = 0; while (++s[i] == P) { s[i] = 0; i++; } }
        int rep = 1, d = K;
        i64 cj[K], nx[K];
        for (int i = 0; i < K; i++) cj[i] = s[i];
        for (int j = 1; j < K; j++) {
            fr(cj, nx);
            for (int i = 0; i < K; i++) cj[i] = nx[i];
            i64 m = idx(cj);
            if (m < n) { rep = 0; break; }
            if (m == n) { d = j; break; }
        }
        if (!rep) continue;
        i64 v[K] = {0}, t[K];
        v[0] = dc[DEG];
        for (int e = DEG - 1; e >= 0; e--) { mul(v, s, t); for (int i = 0; i < K; i++) v[i] = t[i]; v[0] = (v[0] + dc[e]) % P; }
        int zero = 1; for (int i = 0; i < K; i++) if (v[i]) zero = 0;
        if (zero) { n0 += d; continue; }
        i64 w[K], pr[K];
        for (int i = 0; i < K; i++) { w[i] = v[i]; pr[i] = v[i]; }
        for (int j = 1; j < K; j++) { fr(w, nx); for (int i = 0; i < K; i++) w[i] = nx[i]; mul(pr, w, t); for (int i = 0; i < K; i++) pr[i] = t[i]; }
        hist[cls[pr[0]]] += d;
    }
    printf("%lld %lld %lld %lld\n", (long long)n0, (long long)hist[0], (long long)hist[1], (long long)hist[2]);
    return 0;
}
"""


def hist_c(Dp, F, workdir="/tmp/wss/ns_c"):
    """(n0, class histogram of D(s), s in F_q) by the compiled kernel: one element per Frobenius orbit,
    weighted by the orbit size (D has coefficients in F_p)."""
    import os
    import subprocess
    os.makedirs(workdir, exist_ok=True)
    deg = len(Dp) - 1
    exe = os.path.join(workdir, f"count_p{F.p}_k{F.k}_d{deg}")
    if not os.path.exists(exe):
        src = exe + ".c"
        with open(src, "w") as fh:
            fh.write(f"#define P {F.p}\n#define K {F.k}\n#define DEG {deg}\n" + C_SOURCE)
        subprocess.run(["gcc", "-O2", "-o", exe, src], check=True)
    data = " ".join(str(int(x)) for x in list(F.flow) + list(Dp) + list(F.frob.ravel()) + list(F.cls))
    out = subprocess.run([exe], input=data, capture_output=True, text=True, check=True).stdout.split()
    n0, h0, h1, h2 = (int(x) for x in out)
    assert n0 + h0 + h1 + h2 == F.q
    return n0, [h0, h1, h2]


def hist_numpy(Dp, F):
    p, q = F.p, F.q
    hist, n0 = [0, 0, 0], 0
    for a in range(0, q, CHUNK):
        S = F.elements(a, min(q, a + CHUNK))
        V = np.zeros_like(S)
        V[:, 0] = Dp[-1]
        for c in reversed(Dp[:-1]):
            V = F.mul(V, S)
            V[:, 0] = (V[:, 0] + c) % p
        zero = ~V.any(axis=1)
        n0 += int(zero.sum())
        cl = F.norm_class(V)
        for c in range(3):
            hist[c] += int(((cl == c) & ~zero).sum())
    return n0, hist


def count_surface(D, F, brute=False):
    """#S(F_q) for Y^3 - X^3 = D(s) Z^3 (q = 1 mod 3), and the number of roots of D in F_q."""
    p, q = F.p, F.q
    Dp = [c % p for c in D]
    naff = naff_brute(F) if brute else naff_jacobi(F)
    n0, hist = hist_numpy(Dp, F) if brute else hist_c(Dp, F)
    lc_cls = int(F.norm_class(F.const(Dp[-1]))[0])
    total = sum(hist[c] * (naff[c] + 3) for c in range(3)) + n0 * (3 * q + 1) + naff[lc_cls] + 3
    return total, n0


def remainder_poly(D, p):
    """Characteristic polynomial of Frobenius on the complement of the known classes, with diagnostics."""
    deg = len(D) - 1
    chi = deg // 3
    b2 = 12 * chi - 2
    known = 2 + 2 * deg + 4
    n = b2 - known
    m = n // 2
    counts, s = [], []
    for k in range(1, m + 1):
        F = Field(p, k)
        q = F.q
        tot, n0 = count_surface(D, F)
        counts.append({"k": k, "S": tot, "roots": n0})
        s.append(tot - 1 - q * q - q * (2 + 2 * n0 + 4))
    c = [1]
    for k in range(1, m + 1):
        acc = s[k - 1] + sum(c[j] * s[k - 1 - j] for j in range(1, k))
        assert acc % k == 0, "Newton identity not integral: point counts inconsistent"
        c.append(-acc // k)
    a = [0] * (n + 1)
    for j in range(m + 1):
        a[n - j] = c[j]
    for i in range(m):
        a[i] = a[n - i] * p ** (n - 2 * i)
    x = pari("x")
    P = sum(a[i] * x ** i for i in range(n + 1))
    weil = all(abs(abs(complex(r)) - p) < 1e-6 * p for r in pari.polroots(P))
    mult = {}
    for mm in CYCLO:
        g = pari.subst(pari.polcyclo(mm, "y"), "y", x / p) * p ** int(pari.eulerphi(mm))
        R, e = P, 0
        while pari.poldegree(R, "x") >= pari.poldegree(g, "x") and pari.lift(pari.Mod(R, g)) == 0:
            R, e = R / g, e + 1
        if e:
            mult[mm] = e
    return {"p": p, "traces": s, "counts": counts, "charpoly": str(P), "weil_ok": weil,
            "cyclotomic": {str(mm): e for mm, e in mult.items()},
            "root_p": int(pari.subst(P, "x", p)) == 0,
            "rho_bound": known + sum(e * int(pari.eulerphi(mm)) for mm, e in mult.items())}


def good(D, p):
    if p % 3 != 1 or D[-1] % p == 0:
        return False
    Dp = pari.Pol([pari.Mod(c, p) for c in reversed(D)], "s")
    return pari.poldegree(pari.gcd(Dp, pari.deriv(Dp, "s")), "s") == 0


def integral(cells):
    """Scale rational polynomials by a common integer (a cube factor of D) to integer coefficients."""
    den = 1
    for f in cells:
        den = int(pari.lcm(den, pari.denominator(pari.content(f))))
    return [pari.simplify(f * den) for f in cells]


def coeffs(f, var="s"):
    return [int(pari.polcoef(f, i, var)) for i in range(int(pari.poldegree(f, var)) + 1)]


def independent(X0, Y0, X1, Y1):
    """M0 = (X0, Y0), M1 = (X1, Y1) on Y^3 - X^3 = D(s) are Z-independent over Q(s) if they are at one
    specialization s0 (a relation n0 M0 = n1 M1 over Q(s) would specialize): returns (s0, height det)."""
    for k in range(2, 40):
        s0 = pari(k) / 3
        x0, y0, x1, y1 = (pari.subst(f, "s", s0) for f in (X0, Y0, X1, Y1))
        Dv = y0 ** 3 - x0 ** 3
        if Dv == 0 or y1 ** 3 - x1 ** 3 != Dv or y0 == x0 or y1 == x1:
            continue
        E = pari.ellinit([0, 0, 0, 0, -432 * Dv ** 2])
        pts = [[12 * Dv / (y - x), -36 * Dv * (x + y) / (y - x)] for x, y in ((x0, y0), (x1, y1))]
        det = float(pari.matdet(pari.ellheightmatrix(E, pts)))
        if det > 1e-8:
            return str(s0), det
    return None, 0.0


def cube_free(Dpol):
    """Remove cube factors (X -> f X is an isomorphism over Q(s)); returns (integer coefficients, note).
    A square factor (a fiber of type IV*) or a degree not divisible by 3 is not handled."""
    fa = pari.factor(Dpol)  # factors only; the constant is kept by dividing D itself
    out, removed = Dpol, []
    for i in range(int(pari.matsize(fa)[0])):
        f, e = fa[i, 0], int(fa[i, 1])
        if pari.poldegree(f, "s") == 0:
            continue
        if e % 3 == 2:
            return None, "square factor (IV* fiber)"
        if e >= 3:
            removed.append(f"({f})^{e - e % 3}")
            q, r = pari.divrem(out, f ** (e - e % 3), "s")
            assert r == 0
            out = q
    out = pari.simplify(out)
    assert all(pari.denominator(pari.polcoef(out, i, "s")) == 1 for i in range(int(pari.poldegree(out, "s")) + 1))
    if int(pari.poldegree(out, "s")) % 3:
        return None, "degree not divisible by 3"
    return coeffs(out), (" removed " + " ".join(removed)) if removed else ""


def certify(D, primes):
    """Stop at the first good prime p = 1 (mod 3) whose remainder polynomial has no root equal to p:
    then rank E(F_p(s)) = 4, hence rank E(Q(zeta)(s)) = 4 and rank E(Q(s)) = 2 (reduction modulo a good
    prime is injective on the Mordell-Weil group of the function field modulo torsion).  The geometric
    bound rho_bound (all roots p * root of unity, with multiplicity) is recorded for information."""
    tried = []
    for p in primes:
        if not good(D, p):
            continue
        r = remainder_poly(D, p)
        tried.append({k: r[k] for k in ("p", "weil_ok", "root_p", "cyclotomic", "rho_bound")})
        if not r["weil_ok"]:
            return {"certified": False, "error": "Weil check failed", "tried": tried, "last": r}
        if not r["root_p"]:
            return {"certified": True, "by": p, "charpoly": r["charpoly"], "traces": r["traces"], "tried": tried}
    return {"certified": False, "tried": tried}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--k3-check", action="store_true", help="mu = 3/4 row curve at p = 13, 31 (compare row_k3)")
    ap.add_argument("--line-height", type=int, default=0)
    ap.add_argument("--lines", nargs="*")
    ap.add_argument("--primes", nargs="*", type=int, default=[7, 13, 19, 31, 37, 43])
    ap.add_argument("--out", default="-")
    args = ap.parse_args()
    if args.k3_check:
        for p, k in ((7, 1), (7, 2), (7, 3), (13, 1), (13, 2), (19, 2), (7, 4), (7, 5)):
            F = Field(p, k)
            nb, nj = naff_brute(F), naff_jacobi(F)
            assert nb == nj, (p, k, nb, nj)
        print(json.dumps({"jacobi_formula_matches_brute_force": True}), flush=True)
        import witness_search_twisted_cubic as tc
        a, b, c, d = integral(tc.cells(Fraction(0)))
        D9 = coeffs(pari.simplify(c ** 3 - a ** 3))
        for p, k in ((7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (13, 1), (13, 2), (13, 3), (19, 2)):
            F = Field(p, k)
            Dp = [x % p for x in D9]
            assert hist_c(Dp, F) == hist_numpy(Dp, F), (p, k)
        print(json.dumps({"c_kernel_matches_numpy": True}), flush=True)
        AF = [Fraction(-37, 4), Fraction(59, 2), Fraction(-37, 4)]
        CF = [Fraction(-555, 64), Fraction(1197, 32), Fraction(1221, 64)]
        s = pari("s")
        a = sum(int(x * 64) * s ** i for i, x in enumerate(AF))
        c = sum(int(x * 64) * s ** i for i, x in enumerate(CF))
        D = coeffs(pari.simplify(c ** 3 - a ** 3))
        for p in (13, 31):
            r = remainder_poly(D, p)
            print(json.dumps({"p": p, "counts": r["counts"], "charpoly": r["charpoly"], "weil_ok": r["weil_ok"],
                              "cyclotomic": r["cyclotomic"]}), flush=True)
        return
    import witness_search_twisted_cubic as tc
    if args.lines:
        Ls = [Fraction(x) for x in args.lines]
    else:
        H = args.line_height
        Ls = sorted({Fraction(pp, qq) for qq in range(1, H + 1) for pp in range(-H, H + 1)}
                    - {Fraction(3), Fraction(-3)}, key=lambda x: (max(abs(x.numerator), x.denominator), x))
    out = open(args.out, "a") if args.out != "-" else None
    for L in Ls:
        a, b, c, d = integral(tc.cells(L))
        rec = {"L": str(L)}
        t0 = time.time()
        for name, (X0, Y0, X1, Y1) in (("row", (a, c, d, b)), ("col", (a, d, c, b))):
            D, note = cube_free(pari.simplify(Y0 ** 3 - X0 ** 3))
            if D is None:
                rec[name] = {"certified": False, "error": note}
                continue
            s0, det = independent(X0, Y0, X1, Y1)
            if s0 is None:
                rec[name] = {"certified": False, "error": "M0, M1 independence not checked"}
                continue
            rec[name] = certify(D, args.primes)
            rec[name].update(deg_D=len(D) - 1, independence={"s0": s0, "height_det": det})
            if note:
                rec[name]["note"] = note
        rec["seconds"] = round(time.time() - t0, 1)
        line = json.dumps(rec)
        print(line, flush=True)
        if out:
            out.write(line + "\n")
            out.flush()


if __name__ == "__main__":
    main()
