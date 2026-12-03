"""Exact finite-field grids and local-mask sieve."""
import csv
import itertools as it
import json
import math
from collections import Counter, defaultdict
from functools import lru_cache

KNOWN = tuple(range(8))
ARMS = (2, 5, 6, 7)
P_SMALL = (7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97)


def write(name, columns, rows):
    with open(name, 'w') as stream:
        out = csv.writer(stream)
        out.writerow(columns.split())
        out.writerows(rows)


def grids_over_field(q, allowed):
    """Use M00,M01,M02,M10,M20 as coordinates; quotient by cube scalars."""
    ranks = {a: i for i, a in enumerate(allowed)}
    for a, b, d in it.product(allowed, repeat=3):
        prefix = (a, b, d)
        pivot = next((v for v in prefix if v), None)
        if pivot not in (1, None):
            continue
        row1, row2 = [], []
        for c in allowed:
            z = (c+b-a) % q
            if z not in ranks:
                continue
            row2.append((c, z))
            w = (c+d-a) % q
            if w in ranks:
                row1.append((c, z, w))
        for (c, e, f), (g, h) in it.product(row1, row2):
            if (pivot or c or g) != 1:
                continue
            yield a, b, d, c, e, f, g, h, (g+d-a) % q


def mask(v):
    return sum(1 << i for i in KNOWN if v[i] == 0)


def indices(g):
    i, j = g['hole']
    rows = [k for k in range(3) if k != i] + [i]
    cols = [k for k in range(3) if k != j] + [j]
    return it.product(rows, cols)


def flat(g):
    return [g['M'][i][j] for i,j in indices(g)]


def primes(n):
    for p in range(2, math.isqrt(n)+1):
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
    if n > 1:
        yield n


def legendre(n, p):
    s = pow(n % p, (p-1)//2, p)
    return 0 if s == 0 else (1 if s == 1 else -1)


@lru_cache(None)
def omega(p):
    for a in range(2, p):
        w = pow(a, (p-1)//3, p)
        if w != 1:
            return min(w, p-1-w)
    raise ValueError(p)


def cls(n, p, w):
    if n % p == 0:
        return 'zero'
    k = pow(n % p, (p-1)//3, p)
    return (1, w, w*w % p).index(k)


def discriminant(v, p):
    # P = (v[0],v[3],v[6]), Q = (0,v[0]-v[1],v[0]-v[2]).
    a, b, c = v[0], v[3], v[6]
    u, w = a-v[1], a-v[2]
    s = a+b+c-u-w
    return ((a*b+a*c+b*c-u*w)**2 - 4*s*a*b*c) % p, s % p


def convolution(p):
    hist = Counter()
    cubes = {r**3 % p for r in range(p)}
    for v in grids_over_field(p, sorted(cubes)):
        k = mask(v)
        m = v[-1]
        hist[k, 'zero' if not m else 'pass' if m in cubes else 'fail'] += 1
    return hist


def invariant_Ds(s, d, p):
    # For A -> a*A, S -> a*S, D -> a**4*D. In the cube-normalized chart
    # the scaling ambiguity is a cube, so all of these are invariant.
    return legendre(d, p), cls(d, p, omega(p)), cls(s, p, omega(p))


def root_hist(cells):
    """Count lifts by distinct root values with the first root normalized to 1."""
    poly = Counter({0: 1})
    for value, n in Counter(cells).items():
        choices = Counter()
        for k in range(1, min(3, n)+1):
            onto = sum((-1)**j * math.comb(k, j) * (k-j)**n for j in range(k+1))
            choices[k] = math.comb(3, k) * onto
        out = Counter()
        for i, a in poly.items():
            for j, b in choices.items():
                out[i+j] += a*b
        poly = out
    assert sum(poly.values()) == 3**9
    return {i: a//3 for i, a in poly.items()}


def census(p):
    allowed = sorted({r**3 % p for r in range(p)})
    joint, roots, totals = Counter(), Counter(), Counter()
    for v in grids_over_field(p, allowed):
        if v[8] not in allowed:
            continue
        n = sum(x != 0 for x in v)
        totals['compact_base'] += 1
        totals['compact_cover'] += 3**(n-1)
        if n != 9:
            continue
        d, s = discriminant(v, p)
        ds = invariant_Ds(s, d, p)
        distinct = len(set(v))
        totals['unit_base'] += 1
        totals['unit_cover'] += 3**8
        if d and s:
            totals['DS_unit_cover'] += 3**8
        if d and s and len(set(v[:3])) == len(set(v[::3])) == 3:
            totals['noncoincident_PQ_DS_unit_cover'] += 3**8
        joint[*ds, distinct] += 1
        for k, count in root_hist(v).items():
            roots[*ds, k] += count
    return totals, joint, roots


def poisson_binomial(probs):
    mass = [1.]
    for p in probs:
        dist = [0.] * (len(mass)+1)
        for i, a in enumerate(mass):
            dist[i] += a*(1-p)
            dist[i+1] += a*p
        mass = dist
    return mass


def two_sided(dist, k):
    return sum(a for a in dist if a <= dist[k]*(1+1e-10))


def divisor_row(g):
    v = flat(g)
    rr = [g['roots'][i][j] for i,j in indices(g)][:8]
    kinds = defaultdict(set)
    for k, root in enumerate(rr):
        for p in primes(root):
            if p % 3 == 1 and v[8] % p:
                kinds[p].add('block' if k not in ARMS else 'row-arm' if k in (6, 7) else 'col-arm')
    rows = []
    for p, ks in sorted(kinds.items()):
        w = omega(p)
        units = [r % p for r in rr if r % p]
        phase = next((pow(a * pow(b, -1, p) % p, (p-1)//3, p)
                      for a, b in it.combinations(units, 2)
                      if pow(a * pow(b, -1, p) % p, (p-1)//3, p) != 1), w)
        e = cls(v[8], p, phase)
        rows.append((g['id'], p, mask([a % p for a in v]), len(ks), e, phase, cls(v[8], p, w)))
    return rows


def rank(rows, p=3):
    pivots = {}
    for raw in rows:
        v = list(raw)
        for i in range(len(v)):
            a = v[i] % p
            if not a:
                continue
            if i not in pivots:
                pivots[i] = [x*pow(a, -1, p) % p for x in v]
                break
            v = [(x-a*y) % p for x, y in zip(v, pivots[i])]
    return len(pivots)


def symbols(grids, histories):
    rows = list(it.chain.from_iterable(divisor_row(g) for g in grids))
    write('symbols.csv', 'id prime zero_mask kinds oriented_char phase fixed_char', rows)
    for col in (4, 6):
        group = defaultdict(dict)
        for row in rows:
            group[row[0]][row[1]] = row[col]
        pp = sorted({p for syms in group.values() for p in syms})
        small = [p for p in P_SMALL if p in pp]
        print('symbol column', col, 'whole zero-padded', rank([[v.get(p, 0) for p in pp] for v in group.values()]),
              'over', len(pp), 'small', rank([[v.get(p, 0) for p in small] for v in group.values()]), 'over', len(small))
        pairs = []
        for p, q in it.combinations(pp, 2):
            # Remove exact forced zeros from the pairwise comparison.
            obs = [(v[p], v[q]) for v in group.values() if p in v and q in v]
            if len(obs) < 8:
                continue
            pairs.append((p, q, len(obs), rank(obs), rank([[1, *v] for v in obs]),
                          ''.join(f'{a}{b}' for a, b in sorted(set(obs)))))
        write(f'pair_rank_{col}.csv', 'p q observations linear_rank augmented_rank distinct_pairs', pairs)
        print('pair ranks', Counter((a[3], a[4]) for a in pairs))
        print('deficient pairs', [a for a in pairs if a[4] < 3])
        signatures = defaultdict(list)
        for g in group.values():
            k = tuple(g)
            signatures[k].append(list(g.values()))
        seen = [(ps, len(vals), rank(vals), rank([[1,*v] for v in vals])) for ps, vals in signatures.items() if len(vals) >= 3]
        print('repeated signatures n>=3', sorted(seen, key=lambda a: -a[1]))
    exact = []
    for gid, p, k, mult, e, w, fixed_e in rows:
        h = histories.get(p)
        if h:
            a, b = h[k, 'pass'], h[k, 'fail']
            assert a+b and (a if e == 0 else b)
            rate = a/(a+b)
        else:
            rate = 1/3
        exact.append((gid, p, mult, e, rate))
    byprime = defaultdict(list)
    bygrid = defaultdict(list)
    unmasked_bygrid = defaultdict(list)
    for g, p, mult, e, rate in exact:
        byprime[p].append((mult, e, rate))
        bygrid[g].append((p, int(e == 0), rate))
        if p in histories:
            h = histories[p]
            a, b = (sum(h[k, o] for k in range(1, 256)) for o in ('pass', 'fail'))
            unmasked_rate = a/(a+b)
        else:
            unmasked_rate = 1/3
        unmasked_bygrid[g].append(unmasked_rate)
    write('small_prime_rates.csv', 'prime mask_model_n mask_model_expected mask_model_observed original_n original_observed structural_unit_pass structural_unit_total original_mask_expected',
          [(p, len(byprime[p]), sum(a[2] for a in byprime[p]), sum(a[1] == 0 for a in byprime[p]),
            sum(a[0] for a in byprime[p]), sum(a[0] for a in byprime[p] if a[1] == 0),
            sum(h[k, 'pass'] for k in range(1, 256)), sum(h[k, o] for k in range(1, 256) for o in ('pass', 'fail')),
            sum(a[0]*a[2] for a in byprime[p])) for p, h in histories.items()])
    observed = sum(all(a[1] for a in bygrid[g['id']]) for g in grids)
    for label, prob in [
        ('constant-distinct', [3**(-len(bygrid[g['id']])) for g in grids]),
        ('unmasked-local', [math.prod(unmasked_bygrid[g['id']]) for g in grids]),
        ('mask-local', [math.prod(a[2] for a in bygrid[g['id']]) for g in grids]),
    ]:
        dist = poisson_binomial(prob)
        print(label, 'observed', observed, 'expected', sum(prob), 'sd', math.sqrt(sum(x*(1-x) for x in prob)),
              'P_ge', sum(dist[observed:]), 'P_le', sum(dist[:observed+1]), 'P_two', two_sided(dist, observed))
    for label, selector in [('small', lambda p: p <= 100), ('large', lambda p: p > 100)]:
        part = [(m, e, a) for p, obs in byprime.items() if selector(p) for m, e, a in obs]
        dist = poisson_binomial([a for m, e, a in part])
        obs = sum(e == 0 for m, e, a in part)
        print(label, 'distinct', len(part), obs, 'expected', sum(a for m, e, a in part), 'P_two', two_sided(dist, obs),
              'original', sum(m for m,e,a in part), sum(m for m,e,a in part if e==0), 'expected original', sum(m*a for m,e,a in part))
    for p in (7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97):
        part = byprime[p]
        obs = sum(e == 0 for m,e,a in part)
        d = poisson_binomial([a for m,e,a in part])
        print('prime', p, 'n', len(part), 'obs', obs, 'P_two', two_sided(d, obs))


def main():
    grids = json.load(open('grids.json'))
    histories = {p: convolution(p) for p in P_SMALL}
    write('local_masks.csv', 'p mask zero pass fail', [
        (p, k, h[k, 'zero'], h[k, 'pass'], h[k, 'fail'])
        for p, h in histories.items() for k in range(256) if any(h[k, o] for o in ('zero','pass','fail'))])
    symbols(grids, histories)
    totals, joint, root_rows = {}, [], []
    for p in (*P_SMALL[:5], 43, 61, 67, 73, 79, 97):
        totals[p], j, r = census(p)
        joint.extend((p, *k, n) for k,n in j.items())
        root_rows.extend((p, *k, n) for k,n in r.items())
    print('finite census', totals)
    write('finite_totals.csv', 'p unit_base unit_cover DS_unit_cover noncoincident_PQ_DS_unit_cover compact_base compact_cover',
          [(p, *(t[k] for k in ('unit_base', 'unit_cover', 'DS_unit_cover', 'noncoincident_PQ_DS_unit_cover', 'compact_base', 'compact_cover')))
           for p,t in totals.items()])
    write('finite_cells.csv', 'p D_quadratic D_cubic S_cubic distinct_cell_values count', sorted(joint, key=str))
    write('finite_roots.csv', 'p D_quadratic D_cubic S_cubic distinct_actual_roots count', sorted(root_rows, key=str))


if __name__ == '__main__':
    main()
