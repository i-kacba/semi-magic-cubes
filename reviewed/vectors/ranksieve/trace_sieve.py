"""Finite local obstructions to making all marks divisible by an isogeny."""
from itertools import product, permutations, combinations
from collections import defaultdict
from math import prod
from local_sieve import cubes, discr


def trace_flags():
    base = 9
    current = cubes(base)
    joint = defaultdict(set)
    for row in product(current, repeat=3):
        offsets = [x for x in range(base) if all((x+a) % base in current for a in row)]
        for x, y in product(offsets, repeat=2):
            m = {(i,j): (z+w) % base for i,z in enumerate((0,x,y)) for j,w in enumerate(row)}
            if all(a % 3 == 0 for a in m.values()):
                continue
            s, d = discr(0,x,y,*(-v for v in row))
            z_flags = []
            for i,j in m:
                arms = (prod(m[i,k] for k in range(3) if k != j),
                        prod(m[k,j] for k in range(3) if k != i))
                u, l = prod(arms), sum(arms) - s*m[i,j]
                z_flags.append(all((t**3-3*u*t-l) % 9 for t in range(3)))
            r_flags = []
            for pi in permutations(range(3)):
                a,b,c = (m[i,pi[j]]*m[j,pi[i]] for i,j in combinations(range(3),2))
                s1, s2, s3 = a+b+c, a*b+b*c+c*a, a*b*c
                r_flags.append((s1**3-s1*s2-s3) % 3 != 0)
            joint[s%9,d%9].add((any(z_flags),any(r_flags)))
    return joint


if __name__ == "__main__":
    for key, value in sorted(trace_flags().items()):
        print(key, sorted(value))
