"""Certificate: the curve E: Y^2 = X^3 + (3nX + 4nm^2)^2, (n, m) = (67, 64477), has
E(Q) = {O, (0, +-c)}, c = 4*67*64477^2 = 1114151985772.  In particular no rational point has X > 0.

Independent of isogeny_descent.py / zeta_descent.py: Selmer groups are computed here from explicit
covering curves with a complete Q_p-solvability test, not from sampled local points.

    python3 -m venv /tmp/rqr-venv && /tmp/rqr-venv/bin/pip install cypari2 sympy numpy
    /tmp/rqr-venv/bin/python -B rectangle_quotient_rank.py      # about 4 minutes

Sections:
  1. exact identities (sympy): the curve maps used in rectangle_quotient_rank.md;
  2. 3-isogeny Selmer groups via covering curves, for E and two controls;
  3. torsion from point counts;
  4. PARI cross-checks (isogenous curve, unconditional 2-descent ellrank, torsion).
"""

import itertools
from math import comb, gcd

import numpy as np
import sympy as sp

N0, M0 = 67, 64477

# ---------------------------------------------------------------- complete Q_p solvability


def vp(x, p):
    if x == 0:
        return 10**9
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def shift(G, p, u0, v0):
    """G(u0 + p U, v0 + p V) for an affine polynomial {(i, j): c}."""
    out = {}
    for (i, j), c in G.items():
        for a in range(i + 1):
            ca = comb(i, a) * u0 ** (i - a) * p**a
            for b in range(j + 1):
                k = (a, b)
                out[k] = out.get(k, 0) + c * ca * comb(j, b) * v0 ** (j - b) * p**b
    return {k: c for k, c in out.items() if c}


def deriv(G, var):
    out = {}
    for (i, j), c in G.items():
        e = (i, j)[var]
        if e:
            k = (i - 1, j) if var == 0 else (i, j - 1)
            out[k] = out.get(k, 0) + e * c
    return out


def ev(G, u, v, p):
    return sum(c * pow(u, i, p) * pow(v, j, p) for (i, j), c in G.items()) % p


def zeros_mod_p(G, p):
    Gp = {k: c % p for k, c in G.items() if c % p}
    if p < 64:
        return [(u, v) for u in range(p) for v in range(p) if ev(Gp, u, v, p) == 0]
    U = np.arange(p, dtype=np.int64)[:, None]
    V = np.arange(p, dtype=np.int64)[None, :]
    Up, Vp = [np.ones_like(U)], [np.ones_like(V)]
    for _ in range(3):
        Up.append(Up[-1] * U % p)
        Vp.append(Vp[-1] * V % p)
    S = np.zeros((p, p), dtype=np.int64)
    for (i, j), c in Gp.items():
        S = (S + c * (Up[i] * Vp[j] % p)) % p
    us, vs = np.nonzero(S == 0)
    return list(zip(us.tolist(), vs.tolist()))


def affine_solvable(G, p, depth=0):
    """Is there (u, v) in Z_p^2 with G(u, v) = 0?  Hensel at a smooth zero mod p, otherwise
    recurse into each singular residue class.  Terminates for smooth curves."""
    c = min(vp(x, p) for x in G.values())
    G = {k: x // p**c for k, x in G.items()}
    Gu, Gv = deriv(G, 0), deriv(G, 1)
    sing = []
    for (u, v) in zeros_mod_p(G, p):
        if ev(Gu, u, v, p) or ev(Gv, u, v, p):
            return True
        sing.append((u, v))
    if depth > 60:
        raise RuntimeError("no decision at depth 60")
    return any(affine_solvable(shift(G, p, u, v), p, depth + 1) for (u, v) in sing)


def qp_solvable(F, p):
    """Has the ternary form F = {(i, j, k): c} a nonzero zero over Q_p?
    Charts (u, v, 1), (u, 1, p v), (1, p u, p v) cover P^2(Q_p)."""
    charts = []
    for which in range(3):
        out = {}
        for (i, j, k), c in F.items():
            key, cc = [((i, j), c), ((i, k), c * p**k), ((j, k), c * p ** (j + k))][which]
            out[key] = out.get(key, 0) + cc
        charts.append({k: c for k, c in out.items() if c})
    return any(affine_solvable(G, p) for G in charts)


# ---------------------------------------------------------------- Z[zeta], polynomials


def zmul(a, b):  # (x + y zeta), zeta^2 = -1 - zeta
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def zconj(a):
    return (a[0] - a[1], -a[1])


def znorm(a):
    return a[0] * a[0] - a[0] * a[1] + a[1] * a[1]


def split_prime(p):
    for y in range(1, p):
        for x in range(0, 2 * y + 1):
            if x * x - x * y + y * y == p:
                return (x, y)
    raise ValueError(p)


def factor(N):
    N, out, d = abs(N), {}, 2
    while d * d <= N:
        while N % d == 0:
            out[d] = out.get(d, 0) + 1
            N //= d
        d += 1 if d == 2 else 2
    if N > 1:
        out[N] = out.get(N, 0) + 1
    return out


f_, g_, mu_ = sp.symbols("f g mu")
t_, v_, w_ = sp.symbols("t v w")


def to_dict(expr, gens):
    return {k: int(c) for k, c in sp.Poly(sp.expand(expr), *gens).terms()}


def cover_alpha(n, m, d):
    """C_d: d^2 t^3 - v^3 - 2 a d t v w - 2 b d w^3; U = Y + aX + b = d (t/w)^3, X = t v / w^2."""
    a, b = 3 * n, 4 * n * m * m
    return {(3, 0, 0): d * d, (0, 3, 0): -1, (1, 1, 1): -2 * a * d, (0, 0, 3): -2 * b * d}


def cover_alphahat(n, m, e):
    """D_e: N(e)(c1 - 2 c0) - 6 n N(e) N(f, g) mu - kappa mu^3 with e (f + g zeta)^3 = c0 + c1 zeta."""
    kappa = 8 * n * (m * m - n * n)
    A, B = f_**3 + g_**3 - 3 * f_ * g_**2, 3 * f_**2 * g_ - 3 * f_ * g_**2
    c0 = e[0] * A - e[1] * B
    c1 = e[0] * B + e[1] * A - e[1] * B
    Ne, Nfg = znorm(e), f_**2 - f_ * g_ + g_**2
    return to_dict(Ne * (c1 - 2 * c0) - 6 * n * Ne * Nfg * mu_ - kappa * mu_**3, (f_, g_, mu_))


# ---------------------------------------------------------------- 1. exact identities


def identities():
    n, m = sp.symbols("n m")
    a, b = 3 * n, 4 * n * m**2
    kappa = 8 * n * (m**2 - n**2)
    X, Y, x, y, d = sp.symbols("X Y x y d")
    E = lambda X, Y: Y**2 - X**3 - (a * X + b) ** 2
    H = t_**3 - v_**3 - 2 * a * t_ * v_ * w_ - 2 * b * w_**3
    checks = []
    # E is y^2 = x^3 + (3x + T)^2, T = 4 (m/n)^2, via X = n^2 x, Y = n^3 y
    T = 4 * m**2 / n**2
    checks.append(("E(n^2 x, n^3 y) = n^6 E_T(x, y)",
                   sp.simplify(E(n**2 * x, n**3 * y) - n**6 * (y**2 - x**3 - (3 * x + T) ** 2))))
    # phi-hat: H -> E, (t:v:w) -> (t v / w^2, (t^3 + v^3) / (2 w^3)); U = (t/w)^3 on H
    Xh, Yh = t_ * v_ / w_**2, (t_**3 + v_**3) / (2 * w_**3)
    Hp = t_**3 - v_**3 + 2 * a * t_ * v_ * w_ + 2 * b * w_**3
    checks.append(("E(phihat) = H H+ / (4 w^6)", sp.simplify(E(Xh, Yh) - H * Hp / (4 * w_**6))))
    checks.append(("Y + aX + b - (t/w)^3 = -H / (2 w^3)",
                   sp.simplify(Yh + a * Xh + b - t_**3 / w_**3 + H / (2 * w_**3))))
    # C_d covers with U = d (t/w)^3
    Cd = d**2 * t_**3 - v_**3 - 2 * a * d * t_ * v_ * w_ - 2 * b * d * w_**3
    Cdp = d**2 * t_**3 - v_**3 + 2 * a * d * t_ * v_ * w_ + 2 * b * d * w_**3
    Xd, Yd = t_ * v_ / w_**2, (d**2 * t_**3 + v_**3) / (2 * d * w_**3)
    checks.append(("E(C_d map) = C_d C_d+ / (4 d^2 w^6)",
                   sp.simplify(E(Xd, Yd) - Cd * Cdp / (4 * d**2 * w_**6))))
    checks.append(("Y + aX + b - d (t/w)^3 = -C_d / (2 d w^3)",
                   sp.simplify(Yd + a * Xd + b - d * t_**3 / w_**3 + Cd / (2 * d * w_**3))))
    # C_{2b} is H with coordinates (t, w, v / (2b))
    C2b = Cd.subs(d, 2 * b)
    checks.append(("C_2b(t, v, w) = 4 b^2 H(t, w, v / 2b)",
                   sp.expand(C2b - 4 * b**2 * H.subs({v_: w_, w_: v_ / (2 * b)}, simultaneous=True))))
    # factorisation over Z[zeta]: L1 = zeta t - zeta^2 v - 2 n w = (v - 2nw) + (t + v) zeta
    L0 = t_ - v_ - 2 * n * w_
    p0, p1 = v_ - 2 * n * w_, t_ + v_
    NL1 = p0**2 - p0 * p1 + p1**2
    checks.append(("L0 N(L1) - kappa w^3 = H", sp.expand(L0 * NL1 - kappa * w_**3 - H)))
    # D_e -> H: t = c1 - c0 - 2n w, v = c0 + 2n w, w = N(gamma) mu gives H = N(gamma)^3 D_e
    e0, e1 = sp.symbols("e0 e1")
    A, B = f_**3 + g_**3 - 3 * f_ * g_**2, 3 * f_**2 * g_ - 3 * f_ * g_**2
    c0, c1 = e0 * A - e1 * B, e0 * B + e1 * A - e1 * B
    Ne, Ng = e0**2 - e0 * e1 + e1**2, f_**2 - f_ * g_ + g_**2
    De = Ne * (c1 - 2 * c0) - 6 * n * Ne * Ng * mu_ - kappa * mu_**3
    wD = Ng * mu_
    sub = {t_: c1 - c0 - 2 * n * wD, v_: c0 + 2 * n * wD, w_: wD}
    checks.append(("H(D_e map) = N(gamma)^3 D_e", sp.expand(H.subs(sub, simultaneous=True) - Ng**3 * De)))
    # the rational points of D_1: mu = 0 gives -(f+g)(2f-g)(f-2g) = 0
    D1 = De.subs({e0: 1, e1: 0})
    checks.append(("D_1(f, g, 0) + (f+g)(2f-g)(f-2g)",
                   sp.expand(D1.subs(mu_, 0) + (f_ + g_) * (2 * f_ - g_) * (f_ - 2 * g_))))
    ok = True
    for name, val in checks:
        print(f"    {'ok ' if val == 0 else 'BAD'} {name}")
        ok &= val == 0
    assert ok


# ---------------------------------------------------------------- 2. Selmer groups


def selmer(n, m, verbose=True):
    a, b = 3 * n, 4 * n * m * m
    kappa = 8 * n * (m * m - n * n)
    S = sorted(set(factor(6 * b * kappa)))
    rat = sorted(factor(2 * b))                                   # support of U = Y + aX + b
    split = [p for p in sorted(factor(3 * kappa)) if p % 3 == 1]  # support of L1, minus part
    pis = {p: split_prime(p) for p in split}

    def d_of(ex):
        d = 1
        for p, k in zip(rat, ex):
            d *= p**k
        return d

    def e_of(ex):
        e = (1, 0)
        for _ in range(ex[0]):
            e = zmul(e, (0, 1))
        for p, k in zip(split, ex[1:]):
            e = zmul(e, [(1, 0), pis[p], zconj(pis[p])][k])
        return e

    out = {}
    sides = (("alpha", rat, len(rat), lambda ex: cover_alpha(n, m, d_of(ex))),
             ("alphahat", ["zeta"] + [f"pi{p}" for p in split], 1 + len(split),
              lambda ex: cover_alphahat(n, m, e_of(ex))))
    for name, labels, dim, cover in sides:
        cands = list(itertools.product(range(3), repeat=dim))
        local = {p: {ex for ex in cands if qp_solvable(cover(ex), p)} for p in S}
        for p, K in local.items():  # each local set must be a subgroup of F_3^dim
            assert all(tuple((x + y) % 3 for x, y in zip(u, w)) in K for u in K for w in K), (name, p)
        sel = set(cands).intersection(*local.values())
        out[name] = (labels, local, sel)
        if verbose:
            codim = {p: dim - round(np.log(len(K)) / np.log(3)) for p, K in local.items()}
            print(f"    {name}: generators {labels}")
            print(f"      codim of local condition: {codim}")
            print(f"      Selmer group ({len(sel)} elements): {sorted(sel)}")
    da = round(np.log(len(out['alpha'][2])) / np.log(3))
    dh = round(np.log(len(out['alphahat'][2])) / np.log(3))
    if verbose:
        print(f"    rank E(Q) <= dim Sel(alpha) + dim Sel(alphahat) - 1 = {da} + {dh} - 1 = {da + dh - 1}")
    return out, da + dh - 1


def minimal_conditions(labels, local, target):
    """Smallest sets of primes whose local conditions already cut the candidates to target."""
    primes = sorted(local)
    dim = len(labels)
    cands = set(itertools.product(range(3), repeat=dim))
    for r in range(1, len(primes) + 1):
        hits = [P for P in itertools.combinations(primes, r)
                if cands.intersection(*(local[p] for p in P)) == target]
        if hits:
            return hits
    return []


# ---------------------------------------------------------------- 3. torsion


def count_points(n, m, p):
    a, b = 3 * n, 4 * n * m * m
    sq = [0] * p
    for y in range(p):
        sq[y * y % p] += 1
    return 1 + sum(sq[(x**3 + (a * x + b) ** 2) % p] for x in range(p))


def main():
    print("1. Exact identities")
    identities()

    print("\n2. 3-isogeny Selmer groups (complete local solvability of covering curves)")
    print(f"  E = E({N0},{M0}): a = {3 * N0}, c = b = {4 * N0 * M0**2}, "
          f"kappa = 8n(m^2-n^2) = {8 * N0 * (M0**2 - N0**2)} = {factor(8 * N0 * (M0**2 - N0**2))}")
    res, bound = selmer(N0, M0)
    assert bound == 0
    labels, local, sel = res["alpha"]
    assert sel == {(0, 0, 0, 0, 0), (0, 2, 2, 1, 2), (0, 1, 1, 2, 1)}  # <2b>, 2b = 2^3 7^2 61^2 67 151^2
    print("    Sel(alpha) = <2b>, exponents of (2, 7, 61, 67, 151) in 2b = 2^3 7^2 61^2 67 151^2: (0,2,2,1,2)")
    print("    minimal local condition sets, alpha:   ", minimal_conditions(labels, local, sel))
    labels, local, sel = res["alphahat"]
    print("    minimal local condition sets, alphahat:", minimal_conditions(labels, local, sel))

    print("\n  Controls (same code):")
    for n, m, X, Y in ((1, 20, 120, 2360), (19, 5, 7980, 846640), (49, 13, None, None)):
        print(f"  E({n},{m})")
        res, bound = selmer(n, m)
        if X is not None:
            a, b = 3 * n, 4 * n * m * m
            assert Y * Y == X**3 + (a * X + b) ** 2
            U = Y + a * X + b
            fac = factor(U)
            ex = tuple(fac.get(p, 0) % 3 for p in res["alpha"][0])
            assert all(e % 3 == 0 for p, e in fac.items() if p not in res["alpha"][0])
            print(f"    known point ({X},{Y}): alpha class {ex} in Sel(alpha): {ex in res['alpha'][2]}; "
                  f"rank bound {bound} >= 1: {bound >= 1}")
            assert ex in res["alpha"][2] and bound >= 1

    print("\n3. Torsion")
    bad = set(factor(6 * 8 * N0 * (M0**2 - N0**2) * 4 * N0 * M0**2))
    good = [p for p in range(5, 120) if all(p % q for q in range(2, p)) and p not in bad]
    counts = {p: count_points(N0, M0, p) for p in good}
    g = 0
    for c in counts.values():
        g = gcd(g, c)
    print(f"    #E(F_p) for good p: {counts}")
    print(f"    gcd = {g}; E(Q)_tors injects into E(F_p) for good p >= 3, and (0, c) has order 3")
    assert g == 3

    print("\n4. PARI cross-checks")
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10**9, silent=True)
    pari(f"n={N0}; m={M0}; a=3*n; b=4*n*m^2; E=ellinit([0,a^2,0,2*a*b,b^2]);")
    print("    conductor", pari("ellglobalred(E)[1]"), "=", pari("factor(ellglobalred(E)[1])"))
    print("    elltors(E) =", pari("elltors(E)"))
    print("    ellrootno(E) =", pari("ellrootno(E)"))
    print("    ellminimalmodel(E) a-invariants =", pari("ellminimalmodel(E)[1..5]"))
    print("    ellrank(E) =", pari("ellrank(E)"), "(2-descent; Selmer rank computed unconditionally)")
    pari("Iso=ellisogeny(E,[0,b]); E2=ellinit(Iso[1]);")              # E' = E/<(0, c)>
    pari("J=ellinit(ellfromeqn(x^3 - y^3 - 2*a*x*y - 2*b));")       # Jacobian of H at w = 1
    same = pari("ellminimalmodel(J)[1..5] == ellminimalmodel(E2)[1..5]")
    print("    E' = E/<(0,c)> minimal model:", pari("ellminimalmodel(E2)[1..5]"))
    print("    Jacobian of the Hesse cubic H has the same reduced minimal model:", same == 1)
    assert same == 1
    print("    ellrank(E') =", pari("ellrank(E2)"), "  elltors(E') =", pari("elltors(E2)"))


if __name__ == "__main__":
    main()
