"""Choice independence of the Macaulay ranks at a rank-drop (Latin) point and at random points."""
import sys, os
from itertools import combinations
from random import Random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep_jets import setup, analyse, rank_mod_p, p

def ranks(x0, keep, pivot):
    s = setup(x0, keep)
    r = analyse(x0, *s, pivot=pivot)
    return None if not r['pivot_ok'] else (r['deg2'][0], r['deg3'][0], r['deg4'][0], r['deg5'][0])

keeps = {'01': lambda P: P[:2], '12': lambda P: P[1:], '02': lambda P: [P[0], P[2]]}
rnd = Random(3)
for x0 in ([10, 18, 74, 10], [87, 81, 35, 87], [72, 73, 82, 30]):
    seen = set()
    for k, keep in keeps.items():
        for piv in rnd.sample(list(combinations(range(12), 4)), 12):
            r = ranks(x0, keep, piv)
            if r: seen.add(r)
    print(x0, 'distinct (deg2,deg3,deg4,deg5) rank tuples over 3 orderings x 12 pivots:', seen)
