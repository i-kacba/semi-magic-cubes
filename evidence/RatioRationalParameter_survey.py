"""Survey behind RatioRationalParameter.lean (PARI evidence; every theorem is re-checked in Lean).

For k = a/b in lowest terms with 3 not dividing ab, E(3, k^3) is isomorphic to
Wab(3a^2, 36b^6): y^2 = x^3 + (3a^2 x + 36 b^6)^2.

    /tmp/rqr-venv/bin/python -IB RatioRationalParameter_survey.py

Sections:
  1. b = 2, a <= 110 with at most one prime = 1 (mod 3) in 9*64 - a^6: PARI rank bounds, and
     whether 2 is a cube modulo that prime.
  2. Inert cases (no split prime in 9b^6 - a^6) for other b: PARI rank bounds.
  3. The combined test TestTwo (mirror of the Lean definition) against Test9 and against cubic
     residuosity of 2, on the split primes of section 1 and on q = 193 (b = 4, a = 1).
  4. Rank bounds for the three instances, and for the other orientation E(1, 24) of ratio 24.
"""

from math import gcd

from cypari2 import Pari

gp = Pari()
gp.allocatemem(6 * 10**8)
gp.default("nbthreads", 1)


def factor(n):
    f = gp.factor(abs(n))
    return [(int(p), int(e)) for p, e in zip(f[0], f[1])]


def rank(A, B):
    r = gp.ellrank(gp.ellinit([0, A * A, 0, 2 * A * B, B * B]))
    return [int(r[0]), int(r[1])]


def is_cube(c, q):
    return pow(c % q, (q - 1) // 3, q) == 1


def zmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def zconj(x):
    return (x[0] - x[1], -x[1])


ZETA = [(1, 0), (0, 1), (-1, -1)]


def test(p, two):
    """Test9 (two=False) or TestTwo (two=True), as defined in Lean."""
    reps = [(1, 0), p, zmul(p, p), zconj(p), zmul(zconj(p), zconj(p))]
    for i in range(3):
        for a, e in enumerate(reps):
            e = zmul(ZETA[i], e)
            ok2 = two and (e[0] % 2, e[1] % 2) != (1, 0)
            for A in range(9):
                for B in range(9):
                    g = (A, B)
                    Q = zmul(e, zmul(g, zmul(g, g)))
                    q1, q2 = Q[0] % 9, Q[1] % 9
                    if (3 * q1) % 9 and (3 * (q2 - 2 * q1)) % 9 == 0 and not ok2:
                        return False
                    if (3 * q1) % 9 and q2 == 0 and (i, a) != (0, 0) and not ok2:
                        return False
    return True


def pi_of(q):
    s = gp(f"qfbsolve(Qfb(1,-1,1),{q})")
    return (int(s[0]), int(s[1]))


def main():
    print("== 1. b = 2, a <= 110, at most one split prime")
    split_cases = []
    for a in range(1, 111, 2):
        if a % 3 == 0:
            continue
        f = factor(9 * 64 - a ** 6)
        split = [p for p, _ in f if p % 3 == 1]
        if len(split) > 1:
            continue
        cube = [is_cube(2, q) for q in split]
        print(f"a={a} split={split} rank={rank(3 * a * a, 2304)} 2 cube mod q: {cube}", flush=True)
        if split:
            split_cases.append((a, split[0]))
    print("== 2. inert cases for other b (first three a)")
    for b in [4, 5, 7, 8, 10, 11, 13]:
        got = 0
        for a in range(1, 200):
            if gcd(a, b) != 1 or a % 3 == 0:
                continue
            if any(p % 3 == 1 for p, _ in factor(9 * b ** 6 - a ** 6)):
                continue
            print(f"b={b} a={a} rank={rank(3 * a * a, 36 * b ** 6)}", flush=True)
            got += 1
            if got == 3:
                break
    print("== 3. TestTwo against Test9 and cubic residuosity of 2")
    for a, q in [(f"b=2 a={a}", q) for a, q in split_cases] + [("b=4 a=1", 193)]:
        p = pi_of(q)
        print(f"{a} q={q} pi={p} Test9={test(p, False)} TestTwo={test(p, True)} "
              f"2 cube mod q={is_cube(2, q)}", flush=True)
    print("== 4. instances and the other orientation of ratio 24")
    for name, A, B in [("k=7/2", 3 * 49, 2304), ("k=23/2", 3 * 529, 2304),
                       ("k=1/4", 3, 36 * 4 ** 6), ("E(1,24)", 72, 96)]:
        print(name, "rank bounds", rank(A, B), flush=True)


if __name__ == "__main__":
    main()
