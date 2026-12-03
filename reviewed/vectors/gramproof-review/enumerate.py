"""Certificate of the 512 sublevels and their strict chains."""
from collections import Counter
from functools import cache
from itertools import permutations

cells = set(range(9))
rows = [{3*i+j for j in range(3)} for i in range(3)]
cols = [{3*i+j for i in range(3)} for j in range(3)]
trans = [{3*i+j for i, j in enumerate(perm)} for perm in permutations(range(3))]
corners = [{e} | (cells-rows[e//3]-cols[e%3]) for e in cells]

def label(C):
    if not C:
        return 'empty'
    if C == cells:
        return 'complement of empty sublevel'
    if any(C <= axis for axis in rows + cols):
        return f'row or column, size {len(C)}'
    if C in trans:
        return 'transversal'
    if C in corners:
        return 'corner and opposite block'
    raise AssertionError(C)

good = []
for m in range(1<<9):
    S = frozenset(i for i in cells if m & (1<<i))
    if all(len(S&T) in (0,2,3) for T in trans):
        good.append(S)

@cache
def chains(start):
    if start == cells:
        return ((start,),)
    return tuple((start,)+tail for S in good if start<S for tail in chains(S))

support = Counter()
for S0 in good:
    if not S0:
        continue
    for chain in chains(S0):
        C = cells-S0
        f = {i: next(j for j, S in enumerate(chain) if i in S) for i in cells}
        local_excess = set()
        for T in trans:
            vals = sorted(f[e] for e in T)
            assert vals[0] == vals[1]
            local_excess |= {i for i in T if f[i] > vals[0]}
        if C not in corners:
            assert local_excess == C
        else:
            corner = next(e for e in C if C & (rows[e//3]|cols[e%3]) == {e})
            assert local_excess == C or local_excess == C-{corner}
        support[label(C), len(local_excess)] += 1

print('512 tested, good sublevels', len(good))
print('complements', dict(sorted(Counter(label(cells-s) for s in good).items())))
print('weak order types', sum(support.values()))
for key in sorted(support):
    print(key, support[key])
assert len(good)==50 and sum(support.values())==400
print('PASS')
