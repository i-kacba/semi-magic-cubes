# Eight-cube grids from the six-cube seeds; grid Mordell curve data; 3-descent classes of the line points.
import sys, math
from fractions import Fraction as Fr
from collections import Counter
path = sys.argv[1]; LIMIT = int(sys.argv[2])
B = 20000
cubes = {n**3: n for n in range(1, 3*B)}
xs3 = [x**3 for x in range(1, B+1)]
def icbrt(n):
    if n < 0: r = icbrt(-n); return None if r is None else -r
    r = round(n ** (1/3))
    for c in (r-1, r, r+1):
        if c >= 0 and c**3 == n: return c
    return None
def reps(D):            # all positive (x, y) with y^3 - x^3 = D
    out = []; h = 1
    while h**3 < D:
        if D % h == 0:
            t = 4*(D//h) - h*h          # = 3(2x+h)^2
            if t > 0 and t % 3 == 0:
                s = math.isqrt(t//3)
                if s*s == t//3 and (s-h) % 2 == 0 and s > h: out.append(((s-h)//2, (s+h)//2))
        h += 1
    return out
def is_cube_in_F(a, b, D, n):
    # is a + b*sqrt(D) (norm n^3, n rational) a cube (p + q sqrt D)^3 with p^2 - D q^2 = n ?
    # then 4p^3 - 3 n p - a = 0 with p rational.
    num = lambda fr: fr.numerator; den = lambda fr: fr.denominator
    # clear denominators: p = u / w ; search rational roots via exact cubic solve on integers
    L = math.lcm(den(a), den(n))
    A3, A1, A0 = 4, -3*n, -a
    # scale p = t / (2L): 4 t^3/(8L^3) - 3n t/(2L) - a = 0  ->  t^3 - 3 n L^2 t - 2 a L^3 = 0 (integers)
    c1 = -3*n*L*L; c0 = -2*a*L**3
    assert c1.denominator == 1 and c0.denominator == 1
    c1, c0 = int(c1), int(c0)
    # integer root t of t^3 + c1 t + c0: real roots via float then verify nearby integers
    import cmath
    roots = []
    # Cardano numerically
    p_, q_ = c1, c0
    disc = (q_/2)**2 + (p_/3)**3
    cands = set()
    if disc >= 0:
        s = math.sqrt(disc); u = (-q_/2 + s); v = (-q_/2 - s)
        cr = lambda z: math.copysign(abs(z)**(1/3), z)
        cands.add(round(cr(u) + cr(v)))
    else:
        r = 2*math.sqrt(-p_/3); th = math.acos(max(-1, min(1, (3*q_/(p_*r))))) / 3
        for k in range(3): cands.add(round(r*math.cos(th - 2*math.pi*k/3)))
    for t0 in list(cands):
        for t in range(t0-2, t0+3):
            if t**3 + c1*t + c0 == 0:
                p = Fr(t, 2*L); q2 = (p*p - n) / D
                if q2 >= 0:
                    qn, qd = math.isqrt(q2.numerator), math.isqrt(q2.denominator)
                    if qn*qn == q2.numerator and qd*qd == q2.denominator: return True
    return False
stats = Counter(); ratios = []; signs = Counter(); done = 0; sameclass_examples = []
for line in open(path):
    p, q = map(int, line.split())
    tri = []
    for x3 in xs3:
        y = cubes.get(x3 + p)
        if y is None: continue
        z = cubes.get(x3 + q)
        if z is None: continue
        tri.append((cubes[x3], y, z))
    if len(tri) != 2: continue
    known = {(t[0], t[1]) for t in tri}
    for (x2, y2) in reps(p):
        if (x2, y2) in known: continue
        Jval = x2**3 + q
        if icbrt(Jval) is not None: print("FULL GRID?", p, q, x2); continue
        # additive grid: rows = levels (x, y, z), columns = the three chains; P_r = level offsets, Q_s = -x_s^3
        P = [0, p, q]; Q = [-tri[0][0]**3, -tri[1][0]**3, -x2**3]
        cellcube = [[P[r]-Q[s] for s in range(3)] for r in range(3)]
        e1 = lambda v: sum(v); e2 = lambda v: v[0]*v[1]+v[0]*v[2]+v[1]*v[2]; e3 = lambda v: v[0]*v[1]*v[2]
        S, E2, E3 = e1(P)-e1(Q), e2(P)-e2(Q), e3(P)-e3(Q)
        Dh = E2*E2 - 4*S*E3
        signs["Dh>0" if Dh > 0 else "Dh<0"] += 1
        h = lambda T: S*T*T - E2*T + E3
        lines = {}
        for r in range(3):
            v = icbrt(h(P[r]))
            if v is not None: lines["A%d" % r] = (P[r], v)
        for s in range(3):
            w = icbrt(h(Q[s]))
            if w is not None: lines["B%d" % s] = (Q[s], w)
        stats[len(lines)] += 1
        names = sorted(lines)
        for i in range(len(names)):
            for j in range(i+1, len(names)):
                (T1, v1), (T2, v2) = lines[names[i]], lines[names[j]]
                ratios.append(abs(T1 - T2) / (v1*v2))
                # mu = (2 S T - E2) - sqrt(Dh);  gamma = mu1/mu2 = a + b sqrt(Dh), norm (v1/v2)^3
                m1, m2 = 2*S*T1 - E2, 2*S*T2 - E2
                den = Fr(m2*m2 - Dh)
                a = Fr(m1*m2 - Dh) / den; b = Fr(m1 - m2) / den      # (m1 - s)(m2 + s)/(m2^2 - Dh), s = sqrt(Dh)
                same = is_cube_in_F(a, b, Dh, Fr(v1, v2))
                stats["pairs"] += 1; stats["same-class pairs"] += same
                if same and len(sameclass_examples) < 5: sameclass_examples.append((p, q, x2, names[i], names[j]))
        done += 1
        if done >= LIMIT: break
    if done >= LIMIT: break
ratios.sort()
print("eight-cube grids:", done, " rational line points per grid:", {k: v for k, v in stats.items() if isinstance(k, int)})
print("sign of Delta_h:", dict(signs))
print("pairs of line points:", stats["pairs"], " pairs in the same 3-descent class:", stats["same-class pairs"], sameclass_examples)
print("|T_s - T_t| / (v_s v_t): max %.3g  median %.3g" % (ratios[-1], ratios[len(ratios)//2]))
