# Local structure of S and D = Delta_h for additive grids of cubes modulo prime powers.
# Grid: Q_j = -c_0j^3, P_0 = 0, P_i = c_i0^3 - c_00^3; the four cells M_ij (i,j >= 1) must be cubes mod m.
# "Primitive" = not all nine roots divisible by p.  Lifting is not checked here: this is the set of
# residue patterns compatible with nine cubes modulo m (m = 27 uses roots mod 9, which determine cubes mod 27).
import sys, itertools
from collections import Counter

def esym(v):
    return (v[0]+v[1]+v[2], v[0]*v[1]+v[0]*v[2]+v[1]*v[2], v[0]*v[1]*v[2])

def run(p, m, rootmod):
    cubes = {}
    for r in range(rootmod):
        cubes.setdefault(pow(r, 3, m), []).append(r)
    cubeset = set(cubes)
    statsD = Counter(); statsS = Counter(); joint = Counter(); n = 0
    R = range(rootmod)
    for c00 in R:
        for c01 in R:
            for c02 in R:
                Q = [(-pow(c00,3,m)) % m, (-pow(c01,3,m)) % m, (-pow(c02,3,m)) % m]
                for c10 in R:
                    P1 = (pow(c10,3,m) + Q[0]) % m
                    if (P1 - Q[1]) % m not in cubeset or (P1 - Q[2]) % m not in cubeset: continue
                    for c20 in R:
                        P2 = (pow(c20,3,m) + Q[0]) % m
                        if (P2 - Q[1]) % m not in cubeset or (P2 - Q[2]) % m not in cubeset: continue
                        P = [0, P1, P2]
                        cells = [(P[i]-Q[j]) % m for i in range(3) for j in range(3)]
                        if all(x % p == 0 for x in cells): continue      # not primitive at p (cells all divisible)
                        eP, eQ = esym(P), esym(Q)
                        S = (eP[0]-eQ[0]) % m; E2 = (eP[1]-eQ[1]) % m; E3 = (eP[2]-eQ[2]) % m
                        D = (E2*E2 - 4*S*E3) % m
                        statsD[D] += 1; statsS[S] += 1; n += 1
    return n, statsD, statsS

for (p, m, rootmod) in [(3, 9, 9), (3, 27, 9), (7, 7, 7), (7, 49, 49) if False else (13, 13, 13), (2, 8, 8), (19, 19, 19)]:
    n, sD, sS = run(p, m, rootmod)
    allres = set(range(m))
    print(f"mod {m}: patterns {n}")
    print("   D residues that occur:", sorted(sD), " missing:", sorted(allres - set(sD)) if len(allres - set(sD)) < 40 else len(allres - set(sD)))
    print("   S residues that occur:", sorted(sS), " missing:", sorted(allres - set(sS)) if len(allres - set(sS)) < 40 else len(allres - set(sS)))
