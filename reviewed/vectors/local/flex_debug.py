from fractions import Fraction as Fr
import random
from math import isqrt
random.seed(9)
def icbrt(n):
    if n < 0:
        r = icbrt(-n)
        return None if r is None else -r
    r = round(n ** (1/3))
    for t in (r-2, r-1, r, r+1, r+2):
        if t >= 0 and t**3 == n: return t
    lo, hi = 0, 1
    while hi**3 < n: hi *= 2
    while lo < hi:
        mid = (lo+hi)//2
        if mid**3 < n: lo = mid+1
        else: hi = mid
    return lo if lo**3 == n else None
def is_cube(q):
    q = Fr(q)
    a, b = icbrt(q.numerator), icbrt(q.denominator)
    return a is not None and b is not None
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def G(x): return sum(t**3 for t in x)

def setup(y, match, abg):
    (a,b),(c,d),(e,f) = match
    D = (y[a]-y[b], y[c]-y[d], y[e]-y[f]); s = (y[a]+y[b], y[c]+y[d], y[e]+y[f])
    al, be, ga = abg
    assert al*D[0]+be*D[1]+ga*D[2] == 0
    u = (be*be-ga*ga, ga*ga-al*al, al*al-be*be)
    sig = sum(si*ui for si, ui in zip(s, u))
    avec = (al*u[0], be*u[1], ga*u[2])
    for n in ((1,0,0),(0,1,0),(0,0,1)):
        c_ = cross(avec, n); den = sum(Di*ci for Di, ci in zip(D, c_))
        if den != 0: break
    pi = tuple(Fr(-sig*ci, den) for ci in c_)
    # build the 6-vectors
    q = [Fr(0)]*6; z = [Fr(0)]*6
    for (i,j), co, uu, pp in zip(((a,b),(c,d),(e,f)), (al,be,ga), u, pi):
        q[i] = Fr(co); q[j] = Fr(-co)
        z[i] = (uu + pp)/2; z[j] = (uu - pp)/2
    return D, s, u, sig, q, z

ok_cube = True; ok_formula = True; ok_formula2 = True
for trial in range(60):
    P = [random.randint(-90, 90) for _ in range(3)]; Q = [random.randint(-90, 90) for _ in range(3)]
    S = sum(P)-sum(Q); y = [P[0],P[1],P[2],Q[0]+S,Q[1]+S,Q[2]+S]
    for match in (((0,3),(1,4),(2,5)), ((0,1),(3,4),(2,5))):
        (a,b),(c,d),(e,f) = match
        Dv = (y[a]-y[b], y[c]-y[d], y[e]-y[f])
        if 0 in Dv: continue
        for abg in ((0, Dv[2], -Dv[1]), (Dv[1]*3, -Dv[0]*3 + Dv[2]*5, -Dv[1]*5)):
            D, s, u, sig, q, z = setup(y, match, abg)
            # sanity: z in the P^3, G(q)=0, and G(q + e z) = e^3 G(z)
            if sum(z) != 0 or sum(yi*zi for yi, zi in zip(y, z)) != 0 or G(q) != 0: ok_cube = False
            lam = G(z)
            for e_ in (Fr(1), Fr(2), Fr(-3, 7)):
                if G([qi + e_*zi for qi, zi in zip(q, z)]) != e_**3 * lam: ok_cube = False
            # candidate: lam ~ u0 v0 w0 * W * (sig^2 - W^2), W^2 = -B, B = D1^2 v w + D2^2 u w + D3^2 u v
            B = D[0]**2*u[1]*u[2] + D[1]**2*u[0]*u[2] + D[2]**2*u[0]*u[1]
            W2 = -B
            Wn, Wd = isqrt(abs(Fr(W2).numerator)), isqrt(Fr(W2).denominator)
            if W2 < 0 or Wn*Wn != Fr(W2).numerator: ok_formula = False; continue
            W = Fr(Wn, Wd)
            cand = u[0]*u[1]*u[2]*W*(sig*sig - W2)
            if cand == 0 or lam == 0: continue
            if not (is_cube(lam/cand) or is_cube(-lam/cand)): ok_formula = False
            cand2 = u[0]*u[1]*u[2]*(sig*sig - W2)
            if not (is_cube(lam/cand2) or is_cube(-lam/cand2)): ok_formula2 = False
print("G restricted to the flex line is lam * e^3:", ok_cube)
print("lam = u v w W (sigma^2 - W^2) up to cubes:", ok_formula, "  without the factor W:", ok_formula2)

# inspect one case
def small_factor(n):
    n = abs(n); out = {}; p = 2
    while p*p <= n and p < 300000:
        while n % p == 0: out[p] = out.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: out[n] = out.get(n, 0) + 1
    return out
def fac(q):
    q = Fr(q); d = {}
    for p, e in small_factor(q.numerator).items(): d[p] = e
    for p, e in small_factor(q.denominator).items(): d[p] = d.get(p, 0) - e
    return dict(sorted(d.items()))
random.seed(2)
P = [random.randint(-40, 40) for _ in range(3)]; Q = [random.randint(-40, 40) for _ in range(3)]
S = sum(P)-sum(Q); y = [P[0],P[1],P[2],Q[0]+S,Q[1]+S,Q[2]+S]
match = ((0,3),(1,4),(2,5))
(a,b),(c,d),(e,f) = match
Dv = (y[a]-y[b], y[c]-y[d], y[e]-y[f])
abg = (Dv[1]*3, -Dv[0]*3 + Dv[2]*5, -Dv[1]*5)
D, s, u, sig, q, z = setup(y, match, abg)
B = D[0]**2*u[1]*u[2] + D[1]**2*u[0]*u[2] + D[2]**2*u[0]*u[1]
lam = G(z)
print("P,Q", P, Q, "S", S)
print("Delta", D, "u", u, "sigma", sig)
print("B =", B, fac(B), " -B square?", B < 0 and isqrt(-B)**2 == -B, " B square?", B > 0 and isqrt(B)**2 == B)
print("lam =", lam, fac(lam))
print("u v w:", fac(u[0]*u[1]*u[2]), " sigma^2+B:", fac(sig*sig + B), " sigma^2-B:", fac(sig*sig - B))
