"""Classify positive cube differences from the published Thue–Mahler table."""

from ast import literal_eval
from collections import defaultdict
from hashlib import sha256
from math import gcd, lcm
from sys import stdin


SIX_PRIMES = (2, 3, 5, 7, 11, 13)
FORCED_PRIMES = (2, 3, 7, 13)
TABLE_SHA256 = "7e7d7eff9b1cd54c150f16afa0a6b3004940f848122c9616e598ac095ea9155a"


def cube_class(value, primes):
    kernel = 1
    scale = 1
    for prime in primes:
        exponent = 0
        while value % prime == 0:
            value //= prime
            exponent += 1
        quotient, remainder = divmod(exponent, 3)
        kernel *= prime**remainder
        scale *= prime**quotient
    if value == 1:
        return kernel, scale
    return None


def main():
    raw = stdin.buffer.read()
    if sha256(raw).hexdigest() != TABLE_SHA256:
        raise SystemExit("Input does not match the published Thue–Mahler table.")

    pairs = [
        literal_eval(line)
        for line in raw.decode("utf-8").splitlines()
        if line.strip() and not line.startswith("#")
    ]
    assert len(pairs) == len(set(pairs)) == 171
    differences = []
    for u, v in pairs:
        gap = u**3 + v**3
        assert gcd(u, v) == 1 and gap > 0
        assert cube_class(gap, SIX_PRIMES) is not None
        if u > 0 > v:
            differences.append((u, -v, gap))

    for primes in (SIX_PRIMES, FORCED_PRIMES):
        groups = defaultdict(list)
        for x, y, gap in differences:
            decomposition = cube_class(gap, primes)
            if decomposition is not None:
                kernel, scale = decomposition
                groups[kernel].append((x, y, scale))

        assert max(map(len, groups.values())) == 2
        print(f"S = {primes}")
        print(f"{sum(map(len, groups.values()))} primitive pairs in {len(groups)} classes")
        print("k: (x, y, n) with x^3 - y^3 = k*n^3")
        for kernel, representations in sorted(groups.items()):
            print(f"{kernel}: {representations}")
            if len(representations) == 2:
                minimum_gap = kernel * lcm(*(n for _, _, n in representations))**3
                print(f"  smallest integer gap with both representations: {minimum_gap}")


if __name__ == "__main__":
    main()
