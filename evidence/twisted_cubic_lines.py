"""Lines of the Fermat surface a^3 + b^3 = c^3 + d^3, conjugation-invariant sixers and the
intersection numbers of the corresponding twisted cubic classes D = (-K + sum of the sixer)/3
with the 27 lines, printed as 3x3 matrices per family.

Run: python3 -B twisted_cubic_lines.py
"""
import itertools

# I_{al,be}: a=-z^al b, c=-z^be d ; II: a=z^al c, b=z^be d ; III: a=z^al d, b=z^be c
lines = [(F, al, be) for F in ('I', 'II', 'III') for al in range(3) for be in range(3)]

def meet(L, M):
    if L == M:
        return None
    F, a, b = L
    G, c, d = M
    if F == G:
        return a == c or b == d
    pair = {F: (a, b), G: (c, d)}
    if set([F, G]) == {'I', 'II'}:
        (al, be), (ga, de) = pair['I'], pair['II']
        return (al + de - ga - be) % 3 == 0
    if set([F, G]) == {'I', 'III'}:
        (al, be), (ga, de) = pair['I'], pair['III']
        return (al + be + de - ga) % 3 == 0
    (al, be), (ga, de) = pair['II'], pair['III']
    return (be - ga - de + al) % 3 == 0

def conj(L):
    F, a, b = L
    return (F, (-a) % 3, (-b) % 3)

# each line meets exactly 10 others
for L in lines:
    assert sum(1 for M in lines if M != L and meet(L, M)) == 10, L

skew = lambda S: all(not meet(x, y) for x, y in itertools.combinations(S, 2))
sixes = [S for S in itertools.combinations(lines, 6) if skew(S)]
print('sixes', len(sixes))
real = [S for S in sixes if set(map(conj, S)) == set(S)]
print('conjugation-invariant sixes', len(real))
reals = [L for L in lines if conj(L) == L]
print('real lines', reals)
for S in real:
    # D = (-K + sum S)/3 ; D.L = (1 + sum_{E in S} E.L)/3 with E.E=-1, E.L=1 if meet
    def DL(L):
        s = sum((-1 if E == L else (1 if meet(E, L) else 0)) for E in S)
        return (1 + s) / 3
    print('six', S)
    for F in ('I', 'II', 'III'):
        mat = [[DL((F, a, b)) for b in range(3)] for a in range(3)]
        print('  ', F, mat)
