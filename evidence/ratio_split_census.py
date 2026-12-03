"""Census data behind RatioSplitCensus.lean (computation that generates certificates).

For 1 <= k <= 400 with 3 not dividing k, N(k) = k(9 - k^6) and kappa = 8 k^3 (9 - k^6).
Each k is classified by the split primes (p = 1 mod 3) dividing N(k):
  inert   no split prime;
  single  exactly one split prime q, with pi = x + y zeta of norm q;
  multi   at least two distinct split primes.
For single, Test9 is evaluated through the residue table of pi modulo 9.

Everything printed here is re-checked in Lean: factorizations by norm_num, the residue table
and the per-k witnesses by kernel `decide`.

    /tmp/rqr-venv/bin/python -IB ratio_split_census.py          (census summary)
    /tmp/rqr-venv/bin/python -IB ratio_split_census.py lean     (certificate data for Lean)
"""

import sys

from cypari2 import Pari

gp = Pari()
gp.allocatemem(4 * 10**8)


def zmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def zconj(x):
    return (x[0] - x[1], -x[1])


def reps(p):
    return [(1, 0), p, zmul(p, p), zconj(p), zmul(zconj(p), zconj(p))]


ZPOW = [(1, 0), (0, 1), (-1, -1)]
CUBES = sorted({(c[0] % 9, c[1] % 9) for c in
                (zmul((a, b), zmul((a, b), (a, b))) for a in range(9) for b in range(9))})


def test9_res(r):
    """Test9 for a residue pair r = (x mod 9, y mod 9), quantifying over the cube residues."""
    for i in range(3):
        for a, e in enumerate(reps(r)):
            e = zmul(ZPOW[i], e)
            for c in CUBES:
                q = zmul(e, c)
                q1, q2 = q[0] % 9, q[1] % 9
                if (3 * q1) % 9 and (3 * (q2 - 2 * q1)) % 9 == 0:
                    return False
                if (3 * q1) % 9 and q2 == 0 and (i, a) != (0, 0):
                    return False
    return True


PASS = [(a, b) for a in range(9) for b in range(9) if test9_res((a, b))]


def pi_of(q):
    s = gp(f"qfbsolve(Qfb(1,-1,1),{q})")
    x, y = int(s[0]), int(s[1])
    assert x * x - x * y + y * y == q
    return (x, y)


def factor(n):
    f = gp.factor(abs(n))
    return [(int(p), int(e)) for p, e in zip(f[0], f[1])]


def main():
    print("cube residues:", len(CUBES), CUBES)
    print("pass residues:", len(PASS), PASS)
    units = [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]
    closed = all(((zmul(u, r)[0] % 9, zmul(u, r)[1] % 9) in PASS) == (r in PASS)
                 for u in units for r in [(a, b) for a in range(9) for b in range(9)])
    closedc = all(((zconj(r)[0] % 9, zconj(r)[1] % 9) in PASS) == (r in PASS)
                  for r in [(a, b) for a in range(9) for b in range(9)])
    print("pass set closed under units:", closed, "and conjugation:", closedc)
    inert, single, multi = [], [], []
    for k in range(1, 401):
        if k % 3 == 0:
            continue
        N = k * (9 - k ** 6)
        f = factor(N)
        split = [p for p, _ in f if p % 3 == 1]
        if not split:
            inert.append((k, f))
        elif len(split) == 1:
            q = split[0]
            pi = pi_of(q)
            single.append((k, q, pi, (pi[0] % 9, pi[1] % 9) in PASS, f))
        else:
            multi.append((k, split[0], split[1]))
    members = [s for s in single if s[3]]
    print("inert", len(inert), [k for k, _ in inert])
    print("single", len(single), "members", len(members), [s[0] for s in members])
    print("single failing", [(s[0], s[1], s[2]) for s in single if not s[3]])
    print("multi", len(multi))
    print("member factorizations:")
    for k, q, pi, ok, f in members:
        print("  ", k, q, pi, f)
    print("max member factor", max(p for s in members for p, _ in s[4]))
    print("witness split primes (smallest split prime of every non-inert k):",
          sorted({s[1] for s in single} | {m[1] for m in multi}))
    print("second witnesses for multi:", sorted({m[2] for m in multi}))
    print("multi rows:", multi)


def expand(f):
    return [q for q, e in f for _ in range(e)]


def certificates(bound=400):
    """Certificates for RatioSplitCensus.lean.

    members  (k, pi, full factor list): the hypotheses of family_three_cube_split;
    fail     (k, q, pi): a split prime q | N(k) whose pi fails the residue table;
    multi    (k, p1, p2): two distinct split primes dividing N(k).
    For a non-member the certificate with the smaller largest prime is chosen.
    """
    inert, members, fail, multi = [], [], [], []
    for k in range(1, bound + 1):
        if k % 3 == 0:
            continue
        N = k * (9 - k ** 6)
        f = factor(N)
        split = sorted(p for p, _ in f if p % 3 == 1)
        if not split:
            inert.append(k)
            continue
        pis = {q: pi_of(q) for q in split}
        ok = {q: (pis[q][0] % 9, pis[q][1] % 9) in PASS for q in split}
        if len(split) == 1 and ok[split[0]]:
            members.append((k, pis[split[0]], expand(f)))
            continue
        opts = []
        failing = [q for q in split if not ok[q]]
        if failing:
            opts.append((failing[0], ("fail", (k, failing[0], pis[failing[0]]))))
        if len(split) >= 2:
            opts.append((split[1], ("multi", (k, split[0], split[1]))))
        kind, c = min(opts)[1]
        (fail if kind == "fail" else multi).append(c)
    return inert, members, fail, multi


def cube_root(q):
    y = int(gp(f"lift(sqrtn(Mod(3,{q}),3))"))
    assert (y ** 3 - 3) % q == 0
    return y


def wrap(items, indent=4, width=100):
    lines, cur = [], " " * (indent - 1) + "["
    for i, it in enumerate(items):
        piece = it + ("," if i < len(items) - 1 else "]")
        if len(cur) + 1 + len(piece) > width:
            lines.append(cur)
            cur = " " * indent + piece
        else:
            cur += ("" if cur.endswith("[") else " ") + piece
    lines.append(cur)
    return "\n".join(lines)


def pair(x):
    return f"({x[0]}, {x[1]})"


def lean():
    """Print the data blocks of RatioSplitCensus.lean, each after a `### NAME` header."""
    inert, members, fail, multi = certificates()
    qs = {k: pi[0] ** 2 - pi[0] * pi[1] + pi[1] ** 2 for k, pi, _ in members}
    primes = sorted({c[1] for c in fail} | {c[1] for c in multi} | {c[2] for c in multi}
                    | set(qs.values()))
    print("### SUMMARY")
    print(f"-- inert {len(inert)}, members {len(members)}, fail {len(fail)}, multi {len(multi)},"
          f" witness primes {len(primes)} (largest {max(primes)})")
    print("### PASS9")
    print(wrap([pair(r) for r in PASS]))
    print("### MEMBERS")
    print(wrap([f"({k}, {pair(pi)})" for k, pi, _ in members]))
    print("### MEMBER_CASES")
    for k, pi, L in members:
        print(f"  · -- k = {k}, q = {qs[k]}")
        print(f"    exact split_of_factors {wrap([str(r) for r in L], 6)[5:]}")
        print("      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd")
    print("### FAIL")
    print(wrap([f"({k}, {q}, {pair(pi)})" for k, q, pi in fail]))
    print("### MULTI")
    print(wrap([f"({k}, {a}, {b})" for k, a, b in multi]))
    chunks = [primes[i::4] for i in range(4)]
    for i, c in enumerate(chunks):
        print(f"### WP{i + 1}")
        print(wrap([str(q) for q in sorted(c)]))
    print("### TABLE")
    rows = []
    for q in primes:
        pi = pi_of(q)
        passes = (pi[0] % 9, pi[1] % 9) in PASS
        assert passes == (pow(3, (q - 1) // 3, q) != 1), q
        rows.append(f"({q}, {pair(pi)}, {0 if passes else cube_root(q)})")
    print(wrap(rows))


if __name__ == "__main__":
    if sys.argv[1:] == ["lean"]:
        lean()
    else:
        main()
