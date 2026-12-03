#!/usr/bin/env python3
"""Atoms of the leading-order model, their Gram contributions and their
guaranteed-depth functions on Eisenstein combinations n in Z[w]^9.

Cells 0..8 = 3i+j.  Eisenstein integers are pairs (a, b) = a + b*w, w^2+w+1=0.

An atom is a kind of prime (place) together with the cube roots of unity that
(L2) attaches to each line on which it produces a single pole:
  single(c; z, z')      pole set {c};          S-vectors on the two lines through c
  trans(pi0; z1,z2,z3)  pole set pi0;          S-vectors on the three opposite lines
  xshape(c0; z1..z4)    pole set X(c0);        S-vectors on the four lines missing c0
  all                   pole set everything;   no S-vector
An S-vector e_a + w^z e_b means  P_a + [w^z] P_b  lies in the depth-3x formal
subgroup at the chosen prime above p (x = depth of the pole).
Guaranteed depth of n.P at such a prime, in units of x:
   3  if n is a Z[w]-combination of the S-vectors,
   1  if n is such a combination plus arbitrary multiples of the pole cells,
   0  otherwise (nothing is guaranteed);            'all': 1 for every n != 0.
'hard' = exactly one pole coordinate nonzero (exact depth x + v(coefficient),
finite, so n.P != O whenever the atom has positive mass).
"""
import itertools
import numpy as np

CELLS = [(i, j) for i in range(3) for j in range(3)]
IDX = {c: k for k, c in enumerate(CELLS)}
LINES = []
for p in itertools.permutations(range(3)):
    inv = sum(1 for i in range(3) for j in range(i + 1, 3) if p[i] > p[j])
    LINES.append((tuple(IDX[(i, p[i])] for i in range(3)), 1 if inv % 2 == 0 else -1))
LINES_OF = {c: [k for k, (cells, _) in enumerate(LINES) if c in cells] for c in range(9)}
PAIR_LINE = {}   # unordered general-position pair -> (line, third cell)
for k, (cells, _) in enumerate(LINES):
    for pos in range(3):
        a, b = [cells[q] for q in range(3) if q != pos]
        PAIR_LINE[(min(a, b), max(a, b))] = (k, cells[pos])
GP_PAIRS = sorted(PAIR_LINE)          # the 18 pairs with known pairing


def others(k, c):
    return tuple(q for q in LINES[k][0] if q != c)


def mulw(n, z):
    """multiply Eisenstein array (...,2) by w^z"""
    a, b = n[..., 0], n[..., 1]
    z %= 3
    if z == 0:
        return np.stack([a, b], -1)
    if z == 1:
        return np.stack([-b, a - b], -1)
    return np.stack([b - a, -a], -1)


class Atom:
    def __init__(self, name, poles, svecs):
        self.name = name
        self.poles = tuple(sorted(poles))
        self.svecs = svecs            # list of (a, b, z): e_a + w^z e_b

    def conj(self):
        return Atom(self.name + "~", self.poles, [(a, b, (-z) % 3) for a, b, z in self.svecs])

    def gram(self):
        """h contribution (9,) and pairing contribution on GP_PAIRS (18,) per unit mass"""
        h = np.zeros(9)
        for c in self.poles:
            h[c] = 1
        g = np.zeros(len(GP_PAIRS))
        for a, b, z in self.svecs:
            g[GP_PAIRS.index((min(a, b), max(a, b)))] += 2 if z == 0 else -1
        return h, g

    def depth(self, N):
        """N: int array (M,9,2).  Returns (delta, hard) arrays of shape (M,)."""
        M = N.shape[0]
        nz = (N != 0).any(-1)                        # (M,9)
        if self.name == "all":
            return nz.any(1).astype(float), np.zeros(M, bool)
        poles = list(self.poles)
        supp = set()
        for a, b, z in self.svecs:
            supp |= {a, b}
        free = [c for c in range(9) if c not in poles and c not in supp]
        ok = ~nz[:, free].any(1) if free else np.ones(M, bool)
        ok &= self._in_span(N)
        npole = nz[:, poles].sum(1)
        delta = np.where(ok, np.where(npole == 0, 3.0, 1.0), 0.0)
        delta = np.where(nz.any(1), delta, 0.0)
        hard = ok & (npole == 1)
        return delta, hard

    def _in_span(self, N):
        sv = self.svecs
        cells = sorted({q for a, b, z in sv for q in (a, b)})
        if len(cells) == 2 * len(sv):               # disjoint supports
            ok = np.ones(N.shape[0], bool)
            for a, b, z in sv:
                ok &= (N[:, b] == mulw(N[:, a], z)).all(-1)
            return ok
        # X-shape: four S-vectors on a 4-cycle a1-b1, a1-b2, b1-c, b2-c
        (a1, b1, z1), (a2, b2, z2), (a3, b3, z3), (a4, b4, z4) = sv
        assert a1 == a2 and b1 == a3 and b2 == a4 and b3 == b4
        # functional phi = w^(z1+z3) n_a1 - w^z3 n_b1 - w^z4 n_b2 + n_c
        phi = mulw(N[:, a1], z1 + z3) - mulw(N[:, b1], z3) - mulw(N[:, b2], z4) + N[:, b3]
        if (z1 + z3 - z2 - z4) % 3 == 0:
            return (phi == 0).all(-1)
        # index-3 sublattice: phi = 0 mod (1-w);  a+bw = a+b mod (1-w)
        return (phi.sum(-1) % 3) == 0


def canon(zs):
    zs = tuple(z % 3 for z in zs)
    return min(zs, tuple((-z) % 3 for z in zs))


def build_atoms(kinds=("single", "trans", "x", "all")):
    atoms = []
    if "single" in kinds:
        for c in range(9):
            k1, k2 = LINES_OF[c]
            for zs in sorted({canon(z) for z in itertools.product(range(3), repeat=2)}):
                sv = [(*others(k1, c), zs[0]), (*others(k2, c), zs[1])]
                atoms.append(Atom(f"single{CELLS[c]}{zs}", [c], sv))
    if "trans" in kinds:
        for k0, (cells, sgn) in enumerate(LINES):
            for zs in sorted({canon(z) for z in itertools.product(range(3), repeat=3)}):
                sv = []
                for c, z in zip(cells, zs):
                    kk = [k for k in LINES_OF[c] if k != k0][0]
                    sv.append((*others(kk, c), z))
                atoms.append(Atom(f"trans{k0}{zs}", cells, sv))
    if "x" in kinds:
        for c0 in range(9):
            i0, j0 = CELLS[c0]
            arms = [IDX[(i0, j)] for j in range(3) if j != j0] + [IDX[(i, j0)] for i in range(3) if i != i0]
            xc = [c for c in range(9) if c not in arms]
            r1, r2, c1, c2 = arms                     # two row arms, two column arms
            # lines missing c0 pair a row arm with a column arm
            cyc = [(r1, c1), (r1, c2), (c1, r2), (c2, r2)]
            for a, b in cyc:
                assert (min(a, b), max(a, b)) in PAIR_LINE
            for zs in sorted({canon(z) for z in itertools.product(range(3), repeat=4)}):
                sv = [(a, b, z) for (a, b), z in zip(cyc, zs)]
                atoms.append(Atom(f"x{CELLS[c0]}{zs}", xc, sv))
    if "all" in kinds:
        atoms.append(Atom("all", range(9), []))
    return atoms


UNITS = [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]   # 1, w, w^2, -1, -w, -w^2


def emul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def test_vectors(extra_coeffs=((2, 0), (-2, 0), (3, 0), (-3, 0), (1, -1), (-1, 1), (2, 1), (1, 2))):
    """Family of Eisenstein combinations used as depth floors."""
    vecs = set()

    def add(d):
        cells = sorted(d)
        lead = d[cells[0]]
        # normalise by the unit making the first coefficient 'smallest' representative
        best = None
        for u in UNITS:
            t = tuple(sorted((c, emul(v, u)) for c, v in d.items()))
            if best is None or t < best:
                best = t
        vecs.add(best)

    coeffs = UNITS + list(extra_coeffs)
    for c in range(9):
        add({c: (1, 0)})
    for a, b in itertools.combinations(range(9), 2):
        for u in coeffs:
            add({a: (1, 0), b: u})
    for a, b, c in itertools.combinations(range(9), 3):
        for u in UNITS:
            for v in UNITS:
                add({a: (1, 0), b: u, c: v})
    # line vectors with larger third coefficient
    for k, (cells, _) in enumerate(LINES):
        for pos in range(3):
            c = cells[pos]
            a, b = others(k, c)
            for u in UNITS[:3] + [(-1, 0)]:
                for co in coeffs + [(4, 0), (-4, 0), (2, 2), (-2, -2), (0, 2), (0, -2), (1, -2), (-1, 2)]:
                    add({a: (1, 0), b: u, c: co})
    # block vectors: S on one line minus unit times S' on the other, plus multiples of the cell
    for c in range(9):
        k1, k2 = LINES_OF[c]
        a, b = others(k1, c)
        a2, b2 = others(k2, c)
        for z1 in range(3):
            for z2 in range(3):
                for u in UNITS:
                    base = {a: (1, 0), b: UNITS[z1], a2: emul((-1, 0), u), b2: emul(emul((-1, 0), u), UNITS[z2])}
                    add(base)
                    for co in UNITS + [(2, 0), (-2, 0), (4, 0), (-4, 0)]:
                        d = dict(base)
                        d[c] = co
                        add(d)
    out = np.zeros((len(vecs), 9, 2), dtype=np.int64)
    for i, t in enumerate(sorted(vecs)):
        for c, v in t:
            out[i, c] = v
    return out


if __name__ == "__main__":
    atoms = build_atoms()
    N = test_vectors()
    print("atoms:", len(atoms), " test vectors:", len(N))
    from collections import Counter
    print(Counter(a.name.split("(")[0].rstrip("0123456789") for a in atoms))
