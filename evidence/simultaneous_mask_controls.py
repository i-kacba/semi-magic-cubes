"""One integer grid per labelled 3-adic mask, realised at 2, 3, 5 and 7 simultaneously.

The four local certificate lists (EdgeProductTwoAdic, EdgeProductThreeControls,
EdgeProductFiveAdic, EdgeProductSevenAdic) are parsed from the Lean files themselves. For a mask,
take the certificate with that class table from each list. Its conditions depend on the marks
only through the cells modulo p^(3k+K): the cell is p^(3k) u with w^3 = u mod p^K, and the edge
and class data involve only the approximate roots p^k w. So any marks congruent to the
certificate's marks modulo p^N, N = max 3k + K, satisfy the same certificate with u replaced by
cell / p^(3k), and the same approximate roots w (at 7 this fixes the same cube-root branch).
CRT gives such marks for all four primes at once; adding (10 + 10 i) M to r_i and 3 j M to -c_j,
M the product of the four moduli, makes the cells positive, distinct and increasing.

Run: python3 -B simultaneous_mask_controls.py          (checks, prints the 25 grids)
     python3 -B simultaneous_mask_controls.py --lean   (prints the data block of
                                                         SimultaneousMaskControls.lean)
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCES = {2: 'EdgeProductTwoAdic.lean', 3: 'EdgeProductThreeControls.lean',
           5: 'EdgeProductFiveAdic.lean', 7: 'EdgeProductSevenAdic.lean'}
PAIRS = [(0, 1), (0, 2), (1, 2)]


def balanced(s, i):
    """The bracketed Lean term starting at s[i] (`![` or `[`), as a Python value."""
    depth, j = 0, i
    while True:
        if s[j] == '[':
            depth += 1
        elif s[j] == ']':
            depth -= 1
            if depth == 0:
                break
        j += 1
    return eval(s[i:j + 1].replace('![', '['))


def field(entry, name):
    m = re.search(r'\b' + name + r' := ', entry)
    i = m.end()
    if entry[i] == '!':
        return balanced(entry, i + 1)
    return int(re.match(r'-?\d+', entry[i:]).group())


def controls(path):
    text = (HERE / path).read_text()
    block = text[text.index('def controls : List Control := ['):]
    block = block[:block.index('\n]')]
    entries, branches = [], []
    for chunk in block.split('\n  -- ')[1:]:
        comment, entry = chunk.split('\n', 1)
        entries.append({f: field(entry, f) for f in ('r', 'c', 'K', 'k', 'D')})
        b = re.search(r'branches (\[\[.*\]\])', comment)
        branches.append(eval(b.group(1)) if b else None)
    return entries, branches


def mask(D):
    return sum(2 ** (3 * R + C) for R in range(3) for C in range(3) if D[R][C] == 27)


def crt(residues):
    x, m = 0, 1
    for r, n in residues:
        t = ((r - x) * pow(m, -1, n)) % n
        x, m = x + m * t, m * n
    return x % m, m


def main():
    lists = {p: controls(src) for p, src in SOURCES.items()}
    index = {p: {mask(e['D']): n for n, e in enumerate(lists[p][0])} for p in SOURCES}
    masks = sorted(index[3], key=lambda m: (bin(m).count('1'), m))
    assert len(masks) == 25 and all(set(index[p]) == set(masks) for p in SOURCES)
    out = []
    for m in masks:
        cert = {p: lists[p][0][index[p][m]] for p in SOURCES}
        D = cert[3]['D']
        assert all(cert[p]['D'] == D for p in SOURCES)
        mods = {p: p ** (3 * max(max(row) for row in cert[p]['k']) + cert[p]['K']) for p in SOURCES}
        M = 1
        for n in mods.values():
            M *= n
        R = [crt([(cert[p]['r'][i], mods[p]) for p in SOURCES])[0] for i in range(3)]
        C = [crt([(cert[p]['c'][j], mods[p]) for p in SOURCES])[0] for j in range(3)]
        r = [R[i] + (10 + 10 * i) * M for i in range(3)]
        c = [C[j] - 3 * j * M for j in range(3)]
        y = [[r[i] - c[j] for j in range(3)] for i in range(3)]
        assert all(0 < y[i][j] < y[i][j + 1] for i in range(3) for j in range(2))
        assert all(y[i][j] < y[i + 1][j] for i in range(2) for j in range(3))
        assert len({t for row in y for t in row}) == 9
        for p in SOURCES:
            X = cert[p]
            for i in range(3):
                for j in range(3):
                    old = X['r'][i] - X['c'][j]
                    assert (y[i][j] - old) % p ** (3 * X['k'][i][j] + X['K']) == 0
        b7 = lists[7][1][index[7][m]]
        out.append((m, r, c, {p: index[p][m] for p in SOURCES}, b7, M))
    return out


def lean(rows):
    lines = ['def sims : List Sim := [']
    body = []
    for m, r, c, idx, b7, M in rows:
        body.append(f'  -- mask {m:09b} (bit 3R+C), 7-adic branches {b7}\n'
                    f'  {{ r := ![{", ".join(map(str, r))}],\n'
                    f'    c := ![{", ".join(map(str, c))}],\n'
                    f'    i2 := ⟨{idx[2]}, by decide⟩, i3 := ⟨{idx[3]}, by decide⟩, '
                    f'i5 := ⟨{idx[5]}, by decide⟩, i7 := ⟨{idx[7]}, by decide⟩ }}')
    lines.append(',\n'.join(body))
    lines.append(']')
    return '\n'.join(lines)


if __name__ == '__main__':
    rows = main()
    if '--lean' in sys.argv:
        print(lean(rows))
    else:
        for m, r, c, idx, b7, M in rows:
            print(f'mask {m:09b}: indices {idx}, modulus 10^{len(str(M)) - 1}, '
                  f'7-adic branches {b7}')
        print(f'all {len(rows)} masks: one grid congruent to all four local certificates')
