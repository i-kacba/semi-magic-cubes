"""Data and survey behind RatioTwoSplit.lean (computation; Lean re-checks every printed block).

E(3, k^3): Y^2 = X^3 + (3k^3 X + 36k^3)^2 is isomorphic, via (X, Y) = (k^2 x, k^3 y), to
E': y^2 = x^3 + (3k^2 x + 36)^2. For the descent on E' (n = k^2, b = 36) the constant is
kappa' = 2b - 8n^3 = 8(9 - k^6): the primes of k disappear.

    /tmp/rqr-venv/bin/python -IB ratio_two_split.py rank 91 364   (PARI ellrank, evidence only)
    /tmp/rqr-venv/bin/python -IB ratio_two_split.py census        (summary for k <= 400)
    /tmp/rqr-venv/bin/python -IB ratio_two_split.py lean          (data blocks for Lean)
"""

import sys

from cypari2 import Pari

gp = Pari()
gp.allocatemem(6 * 10**8)
gp.default("nbthreads", 1)

OLD_INERT = [1, 2, 11, 17, 23, 41, 46, 80, 82, 173, 227, 257, 290, 293, 334, 382]
OLD_SPLIT = [7, 13, 26, 28, 31, 35, 37, 62, 74, 86, 97, 109, 163, 208, 224, 343, 373, 377, 395]


def factor(n):
    f = gp.factor(abs(n))
    return [(int(p), int(e)) for p, e in zip(f[0], f[1])]


def census(bound=400):
    """members: (k, factor list of |9 - k^6|), all factors = 2 (mod 3);
    witnesses: (k, smallest prime = 1 (mod 3) dividing 9 - k^6)."""
    members, witnesses = [], []
    for k in range(1, bound + 1):
        if k % 3 == 0:
            continue
        f = factor(9 - k ** 6)
        split = [p for p, _ in f if p % 3 == 1]
        if split:
            witnesses.append((k, min(split)))
        else:
            members.append((k, [p for p, e in f for _ in range(e)]))
    return members, witnesses


def rank(ks):
    for k in ks:
        a, b = 3 * k * k, 36
        E = gp.ellinit([0, a * a, 0, 2 * a * b, b * b])
        print(k, "9 - k^6 =", factor(9 - k ** 6), flush=True)
        print(k, "k =", factor(k), "conductor", factor(int(gp.ellglobalred(E)[0])),
              "root number", gp.ellrootno(E), flush=True)
        r = gp.ellrank(E)
        print(k, "ellrank bounds", [int(r[0]), int(r[1])], "points", r[3], flush=True)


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


def lean():
    members, witnesses = census()
    fprimes = sorted({p for _, L in members for p in L})
    wprimes = sorted({p for _, p in witnesses})
    print("### SUMMARY")
    print(f"-- members {len(members)}, witnesses {len(witnesses)}, factor primes {len(fprimes)}"
          f" (largest {max(fprimes)}), witness primes {len(wprimes)} (largest {max(wprimes)})")
    print("### MEMBERS")
    print(wrap([f"({k}, [{', '.join(map(str, L))}])" for k, L in members]))
    print("### WITNESSES")
    print(wrap([f"({k}, {p})" for k, p in witnesses]))
    for name, ps in (("FP", fprimes), ("WP", wprimes)):
        for i in range(3):
            print(f"### {name}{i + 1}")
            print(wrap([str(q) for q in sorted(ps[i::3])]))


def summary():
    members, witnesses = census()
    ks = [k for k, _ in members]
    print("members (every prime of 9 - k^6 is 2 mod 3):", len(ks), ks)
    print("new beyond the inert and single-split lists:",
          [k for k in ks if k not in OLD_INERT + OLD_SPLIT])
    print("old lists contained:", all(k in ks for k in OLD_INERT + OLD_SPLIT))
    print("non-members with a split prime of 9 - k^6:", len(witnesses))
    print("largest member factor:", max(max(L) for _, L in members),
          "largest witness:", max(p for _, p in witnesses))


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "rank":
        rank(map(int, sys.argv[2:]))
    elif mode == "census":
        summary()
    elif mode == "lean":
        lean()
