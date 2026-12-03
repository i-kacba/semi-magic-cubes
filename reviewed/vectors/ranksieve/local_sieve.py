"""Exact projections of primitive p-adic cube grids. No third-party modules."""
from itertools import combinations_with_replacement
from collections import defaultdict
from math import isqrt
import argparse


def prime(n):
    return n >= 2 and all(n % q for q in range(2, isqrt(n) + 1))


def discr(p0, p1, p2, q0, q1, q2):
    s = p0 + p1 + p2 - q0 - q1 - q2
    b = p0*p1 + p0*p2 + p1*p2 - q0*q1 - q0*q2 - q1*q2
    c = p0*p1*p2 - q0*q1*q2
    return s, b*b - 4*s*c


def cubes(m):
    return sorted({pow(x, 3, m) for x in range(m)})


def exact_pairs(p, k):
    # At 3, an exponent 3e+1 does not resolve 3e-valued cells' unit digits.
    modulus = p ** (k + (p == 3 and k % 3 == 1))
    output = p**k
    values = cubes(modulus)
    masks = {a: sum(1 << ((v-a) % modulus) for v in values) for a in values}
    pairs = defaultdict(set)
    if k == 1 and p >= 5:
        targets = {0, 1}
        for s in range(2, p):
            if all(s * pow(t, -1, p) % p not in values for t in targets if t):
                targets.add(s)
        # Only S representatives are needed. S=0 forces D square.
        caps = {s: p if s else (p + 1)//2 for s in targets}
    else:
        targets = None
    if p <= 3:
        # A primitive grid has a unit cell. Move it to (0,0) and scale by
        # its inverse, a unit cube, before enumerating the other entries.
        rows = ((1, b, c) for b, c in combinations_with_replacement(values, 2))
    else:
        rows = combinations_with_replacement(values, 3)
    for a, b, c in rows:
        mask = masks[a] & masks[b] & masks[c]
        offsets = []
        while mask:
            bit = mask & -mask
            offsets.append(bit.bit_length()-1)
            mask -= bit
        for x, y in combinations_with_replacement(offsets, 2):
            s = (a+b+c+x+y) % modulus
            if targets is not None and (s not in targets or len(pairs[s]) == caps[s]):
                continue
            if a % p == b % p == c % p == x % p == y % p == 0:
                continue
            _, d = discr(0, x, y, -a, -b, -c)
            pairs[s % output].add(d % output)
        if targets is not None and all(len(pairs[s]) == caps[s] for s in targets):
            break
    expanded = defaultdict(set)
    if p <= 3:
        for a in {a % output for a in values if a % p}:
            a4 = pow(a, 4, output)
            for s, dset in pairs.items():
                expanded[s*a % output].update(d*a4 % output for d in dset)
        return dict(expanded)
    if targets is None:
        return dict(pairs)
    for s in targets:
        for a in values[1:]:
            expanded[s*a % p].update(d * pow(a, 4, p) % p for d in pairs[s])
    return dict(expanded)


def row_constant(p):
    # P=(u^3,u^3,v^3), Q=0. D=u^9*(u^3-4*v^3).
    c = cubes(p)
    # P=(1,0,0), Q=0 supplies D=0.
    return {0} | {u**3 * (u-4*v) % p for u in c if u for v in c}


def ranges(values, missing_threshold=30, modulus=None):
    if modulus is not None and len(values) > missing_threshold:
        missing = set(range(modulus)) - values
        if len(missing) < len(values):
            return "all" if not missing else "except " + str(sorted(missing))
    return str(sorted(values))


def summarize(p, k, joint):
    m = p**k
    full = set().union(*joint.values())
    grouped = defaultdict(list)
    for s, d in joint.items():
        grouped[tuple(sorted(d))].append(s)
    print(f"{m}: {len(full)}/{m} D, {sum(map(len, joint.values()))} pairs, {len(joint)} S")
    print(" D", ranges(full, modulus=m))
    for d, s in sorted(grouped.items(), key=lambda pair: min(pair[1])):
        print("  S", ranges(set(s), modulus=m), "=> D", ranges(set(d), modulus=m))


def summarize_split(p, joint):
    full = set().union(*joint.values())
    print(f"{p}: {len(full)}/{p} D, {sum(map(len, joint.values()))} pairs")
    print(" D", ranges(full, modulus=p))
    values = cubes(p)
    representatives = [0]
    covered = {0}
    for s in range(1, p):
        if s in covered:
            continue
        covered.update(s*a % p for a in values)
        representatives.append(s)
    for s in representatives:
        reference = set(range(p)) if s else {x*x % p for x in range(p)}
        print(f"  S={s}: missing from {'all residues' if s else 'squares'}",
              sorted(reference - joint.get(s, set())))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--switch", choices=("small", "split", "large"), default="small")
    parser.add_argument("--prime", type=int)
    parser.add_argument("--exponent", type=int, default=1)
    args = parser.parse_args()
    if args.prime:
        summarize(args.prime, args.exponent, exact_pairs(args.prime, args.exponent))
        raise SystemExit
    if args.switch == "small":
        for p, k in [(2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6),
                     (3, 1), (3, 2), (3, 3), (3, 4), (3, 5)]:
            summarize(p, k, exact_pairs(p, k))
    if args.switch == "split":
        for p in range(7, 422, 6):
            if prime(p):
                summarize_split(p, exact_pairs(p, 1))
    if args.switch == "large":
        for p in range(43, 422, 6):
            if prime(p):
                img = row_constant(p)
                print(p, len(img), "missing", sorted(set(range(p))-img))
