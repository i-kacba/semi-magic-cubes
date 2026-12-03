"""Root numbers of the 24 gap classes lambda*g of an additive cube grid, over all rational scales lambda.

W(c) = -w3(c) * prod_{p | c, p = 2 mod 3} (-1) for the cube-free part c (validated against PARI ellrootno).
lambda = 3^e3 * prod_{p in S} p^e_p * lambda', lambda' coprime to 3S; lambda' enters only through
lambda' mod 9 and chi(lambda'), which can take all 12 values.  Exhaustive DFS over e_p.
"""
import sys

def factor(n):
    d = {}; p = 2
    while p * p <= n:
        while n % p == 0: d[p] = d.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: d[n] = d.get(n, 0) + 1
    return d

def gaps(H1, H2, V1, V2):
    As = [V1, V2, V1 + V2]; Bs = [H1, H2, H1 + H2]
    return As + Bs + [A + B for A in As for B in Bs] + [abs(A - B) for A in As for B in Bs]

def W_of(g, vg, e, e3, Bm, Bc):
    f = (e3 + vg.get(3, 0)) % 3
    chi = Bc
    m = Bm
    for p, v in vg.items():
        if p == 3: continue
        ep = e[p]; new = (ep + v) % 3
        m = (m * pow(p, new - ep, 9)) % 9
        if p % 3 == 2 and ((new != 0) != (ep != 0)): chi = -chi
    if f == 1: w3 = -1
    elif f == 2: w3 = 1
    else: w3 = -1 if m in (1, 8) else 1
    return -w3 * chi

def analyze(G, want_all=False):
    G = sorted(set(G))
    vgs = [factor(g) for g in G]
    S = sorted(set(p for vg in vgs for p in vg if p != 3), key=lambda p: -sum(p in vg for vg in vgs))
    gp = [[p for p in vg if p != 3] for vg in vgs]
    import itertools
    best = [99, None]; sols = []
    def can_neg(gi, e, e3, Bm, Bc):
        free = [p for p in gp[gi] if p not in e]
        for vals in itertools.product(range(3), repeat=len(free)):
            ee = dict(e); ee.update(zip(free, vals))
            if W_of(G[gi], vgs[gi], ee, e3, Bm, Bc) == -1: return True
        return False
    for Bm in (1, 2, 4, 5, 7, 8):
        for Bc in (1, -1):
            for e3 in range(3):
                e = {}
                def dfs(i):
                    lb = sum(not can_neg(gi, e, e3, Bm, Bc) for gi in range(len(G)))
                    if lb > best[0] or (lb == best[0] and not want_all and best[1] is not None): return
                    if i == len(S):
                        if lb < best[0] or best[1] is None: best[0] = lb; best[1] = (Bm, Bc, e3, dict(e))
                        if lb == 0: sols.append((Bm, Bc, e3, dict(e)))
                        return
                    p = S[i]
                    for val in range(3):
                        e[p] = val
                        dfs(i + 1)
                    del e[p]
                dfs(0)
    return G, S, tuple(best), sols

def scale_from(sol, S):
    Bm, Bc, e3, e = sol
    lam_S = 3 ** e3
    for p in S: lam_S *= p ** e[p]
    prodp = 1; chiS = 1
    for p in S:
        prodp = prodp * pow(p, e[p], 9) % 9
        if p % 3 == 2 and e[p]: chiS = -chiS
    u = Bm * pow(prodp, -1, 9) % 9; eps = Bc * chiS
    # smallest lambda' coprime to 3S, cube-free, lambda' = u mod 9, chi(lambda') = eps
    lp = 1
    while True:
        f = factor(lp)
        if all(q not in S and q != 3 for q in f) and all(v < 3 for v in f.values()) and lp % 9 == u:
            ch = 1
            for q in f:
                if q % 3 == 2: ch = -ch
            if ch == eps: break
        lp += 1
    return lam_S * lp

if __name__ == "__main__":
    H1, H2, V1, V2 = map(int, sys.argv[1:5])
    G, S, best, sols = analyze(gaps(H1, H2, V1, V2))
    print("gaps", G)
    print("primes", sorted(S))
    print("min number of gap classes with root number +1 over all scales:", best[0])
    if best[0] == 0:
        print("example scale:", scale_from(best[1], S))
    else:
        print("attained at", best[1][:3], "e =", best[1][3], "scale", scale_from(best[1], S))
