"""Finite-field cross-check of the characteristic-zero construction in REPORT.md."""

from collections import defaultdict
from itertools import product


def check(prime):
    cube_roots = defaultdict(list)
    for a in range(prime):
        cube_roots[pow(a, 3, prime)].append(a)
    omega = next(a for a in cube_roots[1] if a != 1)
    phases = (1, omega, omega**2 % prime)
    assert omega in cube_roots  # second column can absorb its constant phase
    affine, distinct, liftable = 0, 0, 0
    witness = None
    for t in range(prime):
        for s in cube_roots[(-1 - t**3) % prime]:
            affine += 1
            offsets = (t, omega*t % prime, s)
            cells = [(r+u) % prime for r, u in product(phases, offsets)]
            e2 = (offsets[0]*offsets[1] + offsets[1]*s + s*t) % prime
            discriminant = (e2**2 - 4*sum(offsets)*(1+offsets[0]*offsets[1]*s)) % prime
            factored = (s-omega**2*t)*(-3*omega*t*t*s-t**3-4) % prime
            assert discriminant == factored
            assert all((cells[0]+cells[3*i+j]-cells[j]-cells[3*i]) % prime == 0
                       for i, j in product(range(3), repeat=2))
            if min(cells) == 0 or len(set(cells)) != 9 or not discriminant:
                continue
            distinct += 1
            ratios = [a * pow(cells[0], -1, prime) % prime for a in cells]
            if not all(a in cube_roots for a in ratios):
                continue
            liftable += 1
            if witness is None:
                roots = [cube_roots[a][0] for a in ratios]
                assert [pow(x, 3, prime) for x in roots] == ratios
                witness = (t, s, discriminant, roots)
    assert witness is not None
    print(f'p={prime}, omega={omega}, affine Fermat points={affine}, '
          f'distinct nonzero D and cells={distinct}, projectively cube-liftable={liftable}')
    print('first (t,s,D,roots with first cell 1) =', witness)


if __name__ == '__main__':
    for p in (271, 1009):
        check(p)
