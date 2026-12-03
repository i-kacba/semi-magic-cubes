"""Admissible index words for a cyclic packet P_i = n_i G + T_i (REPORT.md section 2).

A word (n_a, n_b, n_c) of nonzero integers is admissible if some g >= g0 satisfies, with K = 0
(the most permissive value), for every position i with (j,k) the other two:
   (U_i)  (n_j n_k - n_i^2) g <= CU        (L_i)  -(2 n_j n_k + n_i^2) g <= CL.
gmax(word) = sup of such g (infinite only for n_a = n_b = n_c).  Words are taken up to
permutation of the three positions and the global sign G -> -G.  Exact rational arithmetic.
"""
import sys
from fractions import Fraction as Fr
from itertools import product
from constants import CU, CL, G0

def gmax(w):
    best = None
    for i in range(3):
        j, k = [x for x in range(3) if x != i]
        a = w[j] * w[k] - w[i] ** 2
        b = -(2 * w[j] * w[k] + w[i] ** 2)
        for coef, cst in ((a, CU), (b, CL)):
            if coef > 0:
                v = Fr(cst) / coef
                best = v if best is None else min(best, v)
    return best      # None = unbounded

def canon(w):
    cands = []
    for s in (1, -1):
        v = tuple(sorted((s * x for x in w), key=lambda z: (abs(z), z)))
        cands.append(v)
    return min(cands)

def admissible(N):
    seen = {}
    for w in product([x for x in range(-N, N + 1) if x], repeat=3):
        c = canon(w)
        if c in seen: continue
        g = gmax(c)
        if g is None or g >= G0:
            seen[c] = g
    return seen

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 80
    adm = admissible(N)
    equal = sorted(w for w, g in adm.items() if g is None)
    rest = {w: g for w, g in adm.items() if g is not None}
    print(f"search box |n_i| <= {N}; admissible words up to symmetry: {len(adm)}")
    print(f"  unbounded-g words (all equal, same sign): {len(equal)}  e.g. {equal[:3]} ...  (all of the form (n,n,n))")
    assert all(w[0] == w[1] == w[2] for w in equal)
    mx = max(max(abs(x) for x in w) for w in rest)
    print(f"  other admissible words: {len(rest)}, max index {mx}")
    for thr in (18, 17):
        big = {w: g for w, g in rest.items() if max(abs(x) for x in w) > thr}
        if big:
            print(f"  words with max index > {thr}: {len(big)}, largest gmax among them {float(max(big.values())):.6f} at {max(big, key=big.get)}")
    pure = [w for w in rest if len({abs(x) for x in w}) == 3]
    rep = [w for w in rest if len({abs(x) for x in w}) < 3]
    print(f"  distinct absolute indices: {len(pure)} (max index {max(max(abs(x) for x in w) for w in pure)}),"
          f" repeated absolute index: {len(rep)} (max index {max(max(abs(x) for x in w) for w in rep)})")
    for gthr in (Fr(15, 100), Fr(2, 10), Fr(3, 10), Fr(5, 10), Fr(1)):
        hi = [w for w, g in rest.items() if g > gthr]
        print(f"  words with gmax > {float(gthr)}: {len(hi)}; max index {max(max(abs(x) for x in w) for w in hi) if hi else '-'}")
    with open('words.txt', 'w') as f:
        for w, g in sorted(rest.items(), key=lambda kv: (-kv[1], kv[0])):
            f.write(f"{w[0]} {w[1]} {w[2]} {g.numerator}/{g.denominator} {float(g):.6f}\n")
    print("wrote words.txt")
