"""Depth functions on the 3x3 array with: on each of the six transversals the minimum is
attained at least twice.  f is valid iff every sublevel set S = {f <= v} is 'good':
every transversal meets S in 0, 2 or 3 cells.  Enumerate good sets, all chains of them
(= all valid f up to order-preserving relabelling of values), and the excess supports."""
from itertools import permutations, product
from collections import Counter, defaultdict

CELLS = [(i, j) for i in range(3) for j in range(3)]
IDX = {c: n for n, c in enumerate(CELLS)}
TRANS = [frozenset((i, s[i]) for i in range(3)) for s in permutations(range(3))]
EVEN = [frozenset((i, (i + h) % 3) for i in range(3)) for h in range(3)]
FULL = frozenset(CELLS)

def good(S):
    return all(len(T & S) != 1 for T in TRANS)

subsets = [frozenset(c for n, c in enumerate(CELLS) if m >> n & 1) for m in range(512)]
GOOD = [S for S in subsets if good(S)]

# symmetry group: row perms x column perms x transpose
SYM = []
for r in permutations(range(3)):
    for s in permutations(range(3)):
        for tr in (0, 1):
            SYM.append(lambda c, r=r, s=s, tr=tr: (s[c[1]], r[c[0]]) if tr else (r[c[0]], s[c[1]]))
def canon(S):
    return min(tuple(sorted(g(c) for c in S)) for g in SYM)

def shape(C):
    """name of a complement shape"""
    C = frozenset(C)
    rows = {i for i, j in C}; cols = {j for i, j in C}
    if not C: return 'empty'
    if C == FULL: return 'everything'
    if len(rows) == 1: return f'{len(C)} cells of one row'
    if len(cols) == 1: return f'{len(C)} cells of one column'
    if C in TRANS: return 'one transversal'
    return 'other:' + str(sorted(C))

print('good sets S:', len(GOOD))
cls = Counter(shape(FULL - S) for S in GOOD)
for k, v in sorted(cls.items()): print('  complement', k, v)

# chains: f takes values 0 < 1 < ... < r; S_0 subset S_1 ... S_r = FULL, all good, strictly increasing
chains = []
def extend(chain):
    last = chain[-1]
    if last == FULL:
        chains.append(chain); return
    for S in GOOD:
        if last < S: extend(chain + [S])
for S0 in GOOD:
    if S0: extend([S0])
print('valid depth functions up to order type:', len(chains))

def fvals(chain):
    f = {}
    for v, S in enumerate(chain):
        for c in S:
            f.setdefault(c, v)
    return f

exc_shapes = Counter(); exc_examples = {}
per_line = Counter()
for ch in chains:
    f = fvals(ch)
    exc = set()
    for T in TRANS:
        m = min(f[c] for c in T)
        assert sum(f[c] == m for c in T) >= 2
        exc |= {c for c in T if f[c] > m}
    pos = frozenset(c for c in CELLS if f[c] > 0)           # cells above the global minimum
    key = (shape(exc), shape(pos))
    exc_shapes[key] += 1
    exc_examples.setdefault(key, [[f[(i, j)] for j in range(3)] for i in range(3)])
print('(excess support, cells above the global minimum): count, example')
for k, v in sorted(exc_shapes.items()):
    print(' ', k, v, exc_examples[k])

# structure check: every valid f is (global min m) + g where g is supported on the complement C
# of the minimum set; list the possible C and the restriction of f to C.
print('complements of the minimum set for valid f:')
for k, v in sorted(Counter(shape(FULL - ch[0]) for ch in chains).items()): print(' ', k, v)
