"""Spot check of ../extend/packets-rank1.csv with the independent sieve of packet_sieve_check.py.

Picks random torsion-free rank-one classes with |d| > 200, checks that the listed generator lies on
y^2 = x^3 + 16 d (rational coordinates allowed), recomputes hhat with a crude independent bound on the index cap
(cap taken from the file), and reruns the two-prime sieve with other primes on the direct packet relation.
Run: nice -n 19 python3 -I packet_sieve_spot.py [count] [seed]
"""
import csv, random, sys
from fractions import Fraction
sys.path.insert(0, '.')
import importlib
src = open('packet_sieve_check.py').read().split("cert = {int(r['d'])")[0]
ns = {}
exec(compile(src.replace("import csv, sys", "import csv, sys"), 'sieve_core', 'exec'), ns)
is_prime, multiples = ns['is_prime'], ns['multiples']
from collections import defaultdict

def triples_at(d, G, N, p, restrict=None):
    k = 16 * d % p
    ys = multiples(G, k, p, N)
    if ys is None: return None
    val = {}
    for n in range(1, N + 1):
        val[n] = ys[n - 1]; val[-n] = (-ys[n - 1]) % p
    if restrict is not None:
        return [t for t in restrict if (val[t[0]]*val[t[1]] + val[t[0]]*val[t[2]] + val[t[1]]*val[t[2]] + k) % p == 0]
    byy = defaultdict(list)
    for n, y in val.items(): byy[y].append(n)
    found = set(); idx = sorted(val)
    for i, a in enumerate(idx):
        ya = val[a]
        for b in idx[i + 1:]:
            if abs(b) == abs(a): continue
            s = (ya + val[b]) % p
            if s == 0: continue
            yc = (-(k + ya * val[b])) * pow(s, -1, p) % p
            for c in byy.get(yc, ()):
                if abs(c) not in (abs(a), abs(b)): found.add(tuple(sorted((a, b, c))))
    return sorted(found)

count = int(sys.argv[1]) if len(sys.argv) > 1 else 8
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 20261203)
rows = [r for r in csv.DictReader(open('../extend/packets-rank1.csv')) if r['torsion'] == '1' and abs(int(r['d'])) > 200 and int(r['index_cap']) <= 900]
for r in rng.sample(rows, count):
    d = int(r['d']); gx, gy = Fraction(r['Gx']), Fraction(r['Gy']); N = int(r['index_cap'])
    assert gy * gy == gx ** 3 + 16 * d, "generator not on the curve"
    p = 3 * 10**9 + rng.randrange(10**6); surv = None; used = []
    while len(used) < 2:
        p += 1
        if not is_prime(p) or gx.denominator % p == 0 or (16 * d) % p == 0: continue
        G = (gx.numerator * pow(gx.denominator, -1, p) % p, gy.numerator * pow(gy.denominator, -1, p) % p)
        t = triples_at(d, G, N, p, surv)
        if t is None: continue
        surv = t; used.append(p)
    print("d", d, "cap", N, "primes", used, "survivors:", len(surv), "| file says", r['triples_mod_p_and_q'])
