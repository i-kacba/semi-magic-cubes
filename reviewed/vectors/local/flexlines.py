# Cube classes of rational flex lines of the cubic surface Sigma_y at points of its 15 rational lines.
# At q = (al,-al,be,-be,ga,-ga) on the line of the matching (a b)(c d)(e f), the second asymptotic line L*
# has G|_{L*} = lam * (linear form)^3.  lam mod cubes decides whether the cubic threefold w^3 = G has
# rational lines over L*.  Exponents of the natural linear forms in lam are read off from valuations.
from fractions import Fraction as Fr
from itertools import combinations
import random
random.seed(5)

def vp(n, p):
    n = Fr(n); a = n.numerator; b = n.denominator; v = 0
    while a % p == 0: a //= p; v += 1
    while b % p == 0: b //= p; v -= 1
    return v

def small_factor(n, bound=200000):
    n = abs(n); out = {}
    p = 2
    while p * p <= n and p < bound:
        while n % p == 0: out[p] = out.get(p, 0) + 1; n //= p
        p += 1
    if n > 1 and n < bound * bound: out[n] = out.get(n, 0) + 1
    return out

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

def lam(y, match, pt):
    (a,b),(c,d),(e,f) = match
    D = (y[a]-y[b], y[c]-y[d], y[e]-y[f]); s = (y[a]+y[b], y[c]+y[d], y[e]+y[f])
    al, be, ga = pt(D)
    u = (be*be-ga*ga, ga*ga-al*al, al*al-be*be)
    sig = sum(si*ui for si, ui in zip(s, u))
    avec = (al*u[0], be*u[1], ga*u[2])
    for n in ((1,0,0),(0,1,0),(0,0,1),(1,2,3)):
        c = cross(avec, n); den = sum(Di*ci for Di, ci in zip(D, c))
        if den != 0: break
    else:
        return None
    pi = tuple(Fr(-sig*ci, den) for ci in c)
    return Fr(3,4)*(u[0]*u[1]*u[2] + u[0]*pi[0]**2 + u[1]*pi[1]**2 + u[2]*pi[2]**2)

def forms(P, Q):
    S = sum(P)-sum(Q)
    F = {'S': S}
    for i in range(3):
        for j in range(3): F[f'M{i}{j}'] = P[i]-Q[j]
    for i, k in combinations(range(3), 2):
        F[f'P{i}-P{k}'] = P[i]-P[k]; F[f'Q{i}-Q{k}'] = Q[i]-Q[k]
    for i in range(3):
        for j in range(3): F[f'M{i}{j}-S'] = P[i]-Q[j]-S
    e = lambda v: (sum(v), v[0]*v[1]+v[0]*v[2]+v[1]*v[2], v[0]*v[1]*v[2])
    eP, eQ = e(P), e(Q)
    F['D'] = (eP[1]-eQ[1])**2 - 4*S*(eP[2]-eQ[2])
    return F

points = {'al=0': lambda D: (0, D[2], -D[1]), 'be=0': lambda D: (D[2], 0, -D[0]), 'ga=0': lambda D: (D[1], -D[0], 0),
          'generic': lambda D: (D[1]*3 + 0, -D[0]*3 + D[2]*5, -D[1]*5)}
matchings = {'transversal (P0Q0)(P1Q1)(P2Q2)': ((0,3),(1,4),(2,5)), 'cell (P0P1)(Q0Q1)(P2Q2)': ((0,1),(3,4),(2,5))}
for mname, m in matchings.items():
    for pname, pt in points.items():
        expo = {}
        for trial in range(40):
            P = [random.randint(-900, 900) for _ in range(3)]; Q = [random.randint(-900, 900) for _ in range(3)]
            S = sum(P)-sum(Q); y = [P[0],P[1],P[2],Q[0]+S,Q[1]+S,Q[2]+S]
            L = lam(y, m, pt)
            if L is None or L == 0: continue
            F = forms(P, Q)
            if any(v == 0 for v in F.values()): continue
            for name, val in F.items():
                for p, mult in small_factor(val).items():
                    if p < 50 or mult != 1: continue
                    if any(other != name and F[other] % p == 0 for other in F): continue
                    expo.setdefault(name, set()).add(vp(L, p))
        shown = {k: sorted(v) for k, v in expo.items() if v != {0}}
        print(f"{mname:38s} {pname:8s} nonzero exponents: {shown}")
