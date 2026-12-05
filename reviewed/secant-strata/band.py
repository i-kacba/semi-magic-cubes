import sys, math
from collections import defaultdict
from itertools import combinations
L = int(sys.argv[1])
reps = defaultdict(list)
h = 1
while h**3 < L:
    x = 1
    while True:
        D = h*(3*x*x + 3*x*h + h*h)
        if D >= L: break
        reps[D].append((x, x+h)); x += 1
    h += 1
def cubefree_part(n):
    t = 1; p = 2; m = n
    while p*p*p <= m:
        while m % (p*p*p) == 0:
            m //= p*p*p; t *= p
        p += 1
    return m, t
def det(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
gaps = {D: v for D, v in reps.items() if len(v) >= 3}
triples = sec = 0; ratios = []; secex = []
for D, v in gaps.items():
    D0, t = cubefree_part(D)
    for tri in combinations(v, 3):
        triples += 1
        hs = [math.log(y / math.gcd(x, y)) for x, y in tri]
        ratios.append(max(hs) / (math.log(D0) / 3))
        found = False
        for k in range(3):
            i, j = [m for m in range(3) if m != k]
            neg = (-tri[k][1], -tri[k][0])
            if det(tri[i], tri[j], neg) == 0:
                found = True
        if found:
            sec += 1
            if len(secex) < 6: secex.append((D, D0, t, tri))
ratios.sort()
print("limit", L, "pairs", sum(len(v) for v in reps.values()), "gaps>=3", len(gaps), "triples", triples)
print("triples with a secant relation P_k = P_i + P_j:", sec)
print("height ratio max h / (log D0 / 3): median %.3f  90%% %.3f  max %.3f" % (ratios[len(ratios)//2], ratios[int(.9*len(ratios))], ratios[-1]))
print("share of triples with ratio <= 1.5:", round(sum(r <= 1.5 for r in ratios)/len(ratios), 4), " ratio <= 4:", round(sum(r <= 4 for r in ratios)/len(ratios), 4))
for e in secex: print("secant example:", e)
