#!/usr/bin/env python3
"""Certificate data for PrimitiveRowCensusBox.lean: every primitive row x < y < z <= N,
bucketed by a hash of its exact census shape (H/g, K/g).

Each bucket is packed into one natural number (36 bits per row code (x*4096 + y)*4096 + z)
and the 2^D buckets form the leaves of a complete binary tree indexed by the hash bits
(least significant bit first).  The kernel recomputes every row and its hash, so this data
is only a lookup table: rows missing from it make the check fail, extra entries can only
make it stricter.

Run: python3 -B primitive_row_census_box.py 40 11   (prints the data string)
"""
import math
import sys


def buckets(N, D):
    B = 1 << D
    out = [[] for _ in range(B)]
    for z in range(3, N + 1):
        for y in range(2, z):
            for x in range(1, y):
                if math.gcd(math.gcd(x, y), z) != 1:
                    continue
                H, K = y ** 3 - x ** 3, z ** 3 - x ** 3
                g = math.gcd(H, K)
                out[(H // g + 7919 * (K // g)) % B].append((x * 4096 + y) * 4096 + z)
    return out


def main():
    N, D = int(sys.argv[1]), int(sys.argv[2])
    assert N < 4096
    bs = buckets(N, D)
    packed = []
    for b in bs:
        p = 0
        for i, c in enumerate(b):
            p |= c << (36 * i)
        packed.append(p)
    print("rows %d, buckets %d, largest bucket %d" % (sum(map(len, bs)), len(bs), max(map(len, bs))),
          file=sys.stderr)
    print(" ".join(map(str, packed)))


if __name__ == "__main__":
    main()
