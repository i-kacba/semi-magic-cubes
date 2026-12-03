# Look for universal Z-linear relations among the six points A_i, B_j on the grid Mordell curve,
# using random additive grids over F_p with p = 2 mod 3 (every element has a unique cube root).
import random, itertools
random.seed(7)
def inv(a, p): return pow(a, p-2, p)
def add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    lam = (3*x1*x1) * inv(2*y1, p) % p if P == Q else (y2-y1) * inv(x2-x1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1-x3) - y1) % p)
def mul(k, P, p):
    if k < 0: return mul(-k, (P[0], (-P[1]) % p) if P else None, p)
    R = None
    while k:
        if k & 1: R = add(R, P, p)
        P = add(P, P, p); k >>= 1
    return R
def sample(p):
    while True:
        Pv = random.sample(range(p), 3); Qv = random.sample(range(p), 3)
        if len(set(Pv + Qv)) < 6: continue
        e1 = lambda v: sum(v); e2 = lambda v: v[0]*v[1]+v[0]*v[2]+v[1]*v[2]; e3 = lambda v: v[0]*v[1]*v[2]
        S, E2, E3 = (e1(Pv)-e1(Qv)) % p, (e2(Pv)-e2(Qv)) % p, (e3(Pv)-e3(Qv)) % p
        K = 16*S*S*(E2*E2 - 4*S*E3) % p
        if S == 0 or K == 0: continue
        cr = lambda a: pow(a, (2*p-1)//3, p)      # cube root for p = 2 mod 3
        h = lambda T: (S*T*T - E2*T + E3) % p
        pts = [(4*S*cr(h(T)) % p, 4*S*(2*S*T - E2) % p) for T in Pv + Qv]
        assert all((y*y - x**3 - K) % p == 0 for x, y in pts)
        return pts
vecs = [v for v in itertools.product(range(-2, 3), repeat=6) if any(v)]
alive = None
for p in (1013, 1019, 2003, 5003):
    assert p % 3 == 2
    for _ in range(6):
        pts = sample(p)
        mults = [{k: mul(k, P, p) for k in range(-2, 3)} for P in pts]
        ok = set()
        for v in (vecs if alive is None else alive):
            R = None
            for i, k in enumerate(v):
                if k: R = add(R, mults[i][k], p)
            if R is None: ok.add(v)
        alive = ok
        if not alive: break
    if not alive: break
print("coefficient vectors (A0,A1,A2,B0,B1,B2) in [-2,2]^6 vanishing on every sample:", sorted(alive)[:20], "count", len(alive))
