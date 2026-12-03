"""Is the chart-boundary divisor (a line through a flex) forced into J?  Keep the two
non-flex points of that line (any two of three determine the logs) and run the jet test."""
import sys, os
from random import Random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_jets as ij
from indep_jets import analyse, matrix4, p, PAIRS, affine_points, inv

def setup_flex(x0):
    cells = [c % p for c in matrix4(x0, 1)]
    if 0 in cells or len(set(cells)) < 9:
        return None
    roots = [pow(c, (2 * p - 1) // 3, p) for c in cells]
    pts, nflex = [], 0
    for line in PAIRS:
        a, b, c = [roots[i] * roots[j] % p for i, j in line]
        P = [(t, z) for t, z in affine_points(a, b, c) if t * z % p]
        U3 = [a ** 3 % p, b ** 3 % p, c ** 3 % p]
        flex = len(set(U3)) < 3
        nflex += flex
        need = 2 if flex else 3
        if len(P) != need:
            return None
        pts.append(sorted(P)[:2])
    # discriminant nonzero
    return roots, pts, nflex

rnd = Random(17)
shown = 0
for _ in range(200000):
    a, b, c = (rnd.randrange(1, p) for _ in range(3))
    d = a * c * inv(b) % p          # line 0 (rows 0,1): U0^3 = a c, U1^3 = b d  -> U0 = U1
    x0 = [a, b, c, d]
    s = setup_flex(x0)
    if s is None:
        continue
    roots, pts, nflex = s
    r = analyse(x0, roots, pts)
    if not r['pivot_ok']:
        continue
    print('point', x0, 'lines through a flex:', nflex, 'tangent rank', r['tangent_rank'], 'deg4', r['deg4'], 'deg5', r['deg5'])
    shown += 1
    if shown == 4:
        break
