"""Recompute the data of ExclusiveDiagonalTorsion.lean for the class (7,1,8).

E: y^2 = x^3 + 784, G = (-7, 21), T = (0, 28). Prints the group orders, the cubic-character
homomorphism psi on E(F_13), the row-ratio lists U_l and the sieve survivors mod 72 with and
without the Kummer congruence n + 2t = 1 (mod 3). Same definitions as the Lean file."""
H, K = 152551, 8727992

def inv(a, l): return pow(a % l, l - 2, l)

def addN(l, P, Q):
    if P is None: return Q
    if Q is None: return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2 and y1 == (l - y2) % l: return None
    if x1 == x2: lam = 3 * x1 * x1 * inv(2 * y1, l) % l
    else: lam = (y1 + l - y2) * inv(x1 + l - x2, l) % l
    x3 = (lam * lam + 2 * l - x1 - x2) % l
    return (x3, (l - (lam * (x3 + l - x1) + y1) % l) % l)

def mul(l, P, k):
    R = None
    for _ in range(k): R = addN(l, R, P)
    return R

def pts(l):
    return [None] + [(x, y) for x in range(l) for y in range(l) if (y * y - x ** 3 - 784) % l == 0]

def projN(l, v, q): return l if q % l == 0 else v * inv(q, l) % l

def rowLocal(l):
    """Ratios [c-a : b-a] mod l over all row residues (a, w) != (0, 0)."""
    roots = {}
    for b in range(l): roots.setdefault(b ** 3 % l, []).append(b)
    us = set()
    for a in range(l):
        for w in range(l):
            if a == 0 and w == 0: continue
            for b in roots.get((a ** 3 + H * w ** 3) % l, []):
                for c in roots.get((a ** 3 + K * w ** 3) % l, []):
                    if a == 0 and b == 0 or b == 0 and c == 0 or a == 0 and c == 0: continue
                    d1, d3 = (b + l - a) % l, (c + l - a) % l
                    if (d1, d3) != (0, 0): us.add(projN(l, d3, d1))
                    else: us.add(projN(l, K * (a * a + a * b + b * b), H * (a * a + a * c + c * c)))
    return us

def allowedE(l):
    """Possible reductions of Q = (-7 P0 P1 / P2^2, 49 P0^3 / P2^3 - 28) given the row ratios."""
    U = rowLocal(l)
    A = {None} if 0 in U else set()
    for s in range(l):
        for r in range(l):
            if (r ** 3 - 8 + 7 * s ** 3) % l == 0 and projN(l, 8, 7 * s ** 3) in U:
                A.add(((l - 7 * s * r % l) % l, (49 * s ** 3 + l - 28) % l))
    return A

def psiN(P):
    """Exponent of the cubic character of y + 28 mod 13 (3 = chosen cube root of unity)."""
    if P is None: return 0
    z = (P[1] + 28) % 13
    if z == 0: return 1
    return {1: 0, 3: 1, 9: 2}[pow(z, 4, 13)]

print("#E(F_l):", {l: len(pts(l)) for l in (5, 11, 13, 17, 19, 23, 71)})
P13 = pts(13)
assert all(psiN(addN(13, P, Q)) == (psiN(P) + psiN(Q)) % 3 for P in P13 for Q in P13)
print("psi is a homomorphism on E(F_13); psi(G) =", psiN(((-7) % 13, 21 % 13)),
      "psi(T) =", psiN((0, 28 % 13)), "; 7 is a cube mod 13:", pow(7, 4, 13) == 1)
print("psi on reductions of row points (y = 49 s^3 - 28, s = P0/P2):",
      {psiN((0, (49 * s ** 3 - 28) % 13)) for s in range(13)})
S = (11, 17, 23, 71)
for l in S:
    print(f"l={l}: 72*X = 0 on E(F_l):", all(mul(l, X, 72) is None for X in pts(l)),
          " U =", sorted(rowLocal(l)))
A = {l: allowedE(l) for l in S}
g = {l: ((-7) % l, 21 % l) for l in S}
t = {l: (0, 28 % l) for l in S}
ok = lambda m, s: all(addN(l, mul(l, g[l], m), mul(l, t[l], s)) in A[l] for l in S)
print("survivors (n mod 72, t mod 3) without the congruence:",
      [(m, s) for m in range(72) for s in range(3) if ok(m, s)])
print("survivors with n + 2t = 1 (mod 3):",
      [(m, s) for m in range(72) for s in range(3) if (m + 2 * s) % 3 == 1 and ok(m, s)])

try:  # optional PARI cross-check of the facts quoted in ExclusiveDiagonalMW.md
    import cypari2
except ImportError:
    print("cypari2 not available: PARI cross-check skipped")
else:
    pari = cypari2.Pari()
    pari("e = ellinit([0,0,0,0,784])")
    print("PARI", pari("version()"), "disc =", pari("e.disc"), "=", pari("factor(e.disc)"),
          "; conductor =", pari("ellglobalred(e)[1]"))
    print("PARI ellcard:", {l: int(pari(f"ellcard(e, {l})")) for l in (5, 11, 13, 17, 19, 23, 71)})
    print("PARI elltors:", pari("elltors(e)"), "; ellrank bounds:", pari("ellrank(e)[1..2]"))
