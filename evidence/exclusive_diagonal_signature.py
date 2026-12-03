"""Recompute the certificate lists and the 44 -> 7 reduction of ExclusiveDiagonalSignature.lean (pure Python)."""
from exclusive_diagonal_sieve import S44, H, K
G = (H, K - H, K)
SEVEN = [(1,151,26),(7,1,8),(1,7,8),(31,151,182),(37,1,38),(4921,1,8),(1147,64477,65624)]
PRIMES = (7, 19, 67)
def ex(l): return (l - 1) // 3
def split(l, n):
    j = 0
    while n % l == 0 and n:
        n //= l; j += 1
    return j, n
def sigN(l, n):
    j, u = split(l, n); return (j % 3, pow(u, ex(l), l))
def diffSig(l, gk, gc, x, y):
    d = (y % l + l - x % l) % l
    if d == 0:
        return (gk, gc * pow(3 * (x % l) ** 2, 2 * ex(l)) % l)
    return (0, pow(d, ex(l)) % l)
def allowed(l):
    gs = [sigN(l, g) for g in G]
    out = []
    for a in range(l):
        for w in range(l):
            if a == 0 and w == 0: continue
            for b in range(l):
                if b ** 3 % l != (a ** 3 + H * w ** 3) % l: continue
                for c in range(l):
                    if c ** 3 % l != (a ** 3 + K * w ** 3) % l: continue
                    if (a == 0 and b == 0) or (b == 0 and c == 0) or (a == 0 and c == 0): continue
                    T = (diffSig(l, *gs[0], a, b), diffSig(l, *gs[1], b, c), diffSig(l, *gs[2], a, c))
                    if T not in out: out.append(T)
    return gs, sorted(out)
def mu(l): return sorted({pow(x, ex(l), l) for x in range(1, l)})
def combine(l, s, x): return ((s[0] + x[0]) % 3, s[1] * x[1] % l)
def passes(l, al, t):
    sigs = [sigN(l, n) for n in t]
    return any(all(combine(l, (k, c), sigs[i]) == T[i] for i in range(3)) for k in range(3) for c in mu(l) for T in al)
data = {}
alive = list(S44)
for l in PRIMES:
    gs, al = allowed(l)
    data[l] = (gs, al)
    assert all(split(l, n)[1] % l for t in S44 for n in t)
    alive = [t for t in alive if passes(l, al, t)]
    print(l, "mu", mu(l), "gap sigs", gs, "allowed", len(al), "alive", len(alive))
print("final == seven:", sorted(alive) == sorted(SEVEN))
for l in PRIMES:
    print(l, "n3 ok:", all(g % l ** 3 for g in G), "e:", ex(l), "3e=l-1:", 3 * ex(l) == l - 1)
def lean_triple(T): return "((%d, %d), (%d, %d), (%d, %d))" % (T[0] + T[1] + T[2])
out = []
for l in PRIMES:
    gs, al = data[l]
    out.append("/-- Signature triples of the three root differences of every row, modulo %d. -/" % l)
    out.append("def allowed%d : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) := [\n    %s]\n" % (l, ",\n    ".join(lean_triple(T) for T in al)))
    out.append("def mu%d : List ℕ := %s\n" % (l, mu(l)))
    out.append("def gaps%d : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) := ((%d, %d), (%d, %d), (%d, %d))\n" % ((l,) + gs[0] + gs[1] + gs[2]))
if __name__ == "__main__" and "--lean" in __import__("sys").argv: print("\n".join(out))
