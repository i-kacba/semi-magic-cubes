from itertools import combinations, permutations
from math import gcd
import sys

N = 9
ALL = (1 << N) - 1
rectangles = [(3 * i + j, 3 * k + l, 3 * i + l, 3 * k + j)
              for i, k in combinations(range(3), 2)
              for j, l in combinations(range(3), 2)]


def zero_mask(m):
    return all(sum((m >> e) & 1 for e in rect) != 3 for rect in rectangles)


def coeff_rows(a, b, c):
    return [[(1 if e in (3 * i + j, 0) else -1 if e in (3 * i, j) else 0)
             if not (m >> e) & 1 else 0 for e in range(N)]
            for m in (a, b, c) for i in (1, 2) for j in (1, 2)]


def primitive(r):
    g = gcd(*r)
    return [a//g for a in r] if g else r


def cancel(p, q, i):
    return primitive([p[i]*a-q[i]*b for a,b in zip(q,p)])


def reduce(rows):
    width = len(rows)
    rows = [r + [int(i == j) for j in range(width)] for i, r in enumerate(rows)]
    for i in range(N):
        pivot = next((p for p in rows if p[i] and not any(p[:i])), None)
        if pivot is None:
            continue
        rows = [pivot] + [cancel(pivot, q, i) if q[i] else q for q in rows]
    return [r for r in rows if any(r[:N])]


def conflict(row, types):
    support = [i for i in range(N) if row[i]]
    if len(support) == 1:
        return True
    if len(support) != 2:
        return False
    i, j = support
    return types[i] == types[j] and (row[i]*row[j] > 0 or row[i]+row[j] == 0)


def main():
    masks = [m for m in range(1, ALL) if zero_mask(m)]
    perms = list(permutations(range(3)))
    maps = [[3 * i + j for i in p for j in q] for p in perms for q in perms]
    maps += [[3 * i + j for j in q for i in p] for p in perms for q in perms]
    images = lambda m: set(sum(((m >> j) & 1) << i for i, j in enumerate(p)) for p in maps)
    reps = [m for m in masks if min(images(m)) == m]
    print('minimal masks', reps, flush=True)
    print('triples with a minimal mask', sum(a in reps and a | b | c == ALL and not a & b & c
                                            for a, b, c in combinations(masks, 3)), flush=True)
    totals = [0, 0, 0, 0]
    records = {a: [] for a in reps}
    for a, b, c in combinations(masks, 3):
        if a | b | c != ALL or a & b & c:
            continue
        totals[0] += 1
        types = [(((a >> i) & 1) + 2 * ((b >> i) & 1) + 4 * ((c >> i) & 1)) for i in range(N)]
        rows = reduce(coeff_rows(a, b, c))
        witnesses = [r for r in rows if conflict(r, types)]
        if witnesses:
            totals[1] += 1
        else:
            full = [cancel(p,q,i) for p in rows for q in rows for i in range(N) if p[i] and q[i]]
            witnesses = [r for r in full if conflict(r, types)]
            if witnesses:
                totals[2] += 1
        if not witnesses:
            totals[3] += 1
            print('remaining', a, b, c)
        elif a in records:
            w = min((r[N:] for r in witnesses), key=lambda r: (sum(a != 0 for a in r), sum(map(abs,r))))
            records[a].append((b, c, w))
    print('nonempty proper zero masks:', len(masks))
    print('eligible triples, row conflict, two-row conflict, survivors:', totals)
    if len(sys.argv) > 1:
        with open(sys.argv[1], 'w') as f:
            f.write('import WholeSquareArrangementConics\n\n/-! Integer row certificates for normalized triples of conic zero masks. -/\n')
            f.write('namespace OMA.SemiMagicCubes.WholeSquareArrangementConics\n\n')
            f.write("""/-- The mask indices use nine bits apiece. The twelve signed coefficients
use three bits each, with zero encoded by zero. -/
private def decodeRecord (n : ℕ) : Record :=
  (n % 512, (n >>> 9) % 512, (List.range 12).filterMap fun j =>
    match (n >>> (18 + 3*j)) % 8 with
    | 1 => some (j,1)
    | 2 => some (j,2)
    | 3 => some (j,-1)
    | 4 => some (j,-2)
    | _ => none)

private def decode (chunks : List (ℕ × ℕ)) : List Record :=
  chunks.flatMap fun (size,bits) => (List.range size).map fun i =>
    decodeRecord (bits >>> (54*i))

""")
            digit = {0:0,1:1,2:2,-1:3,-2:4}
            for a, recs in records.items():
                f.write(f'noncomputable def table{a} : List Record := decode [\n')
                packed = [b+(c<<9)+sum(digit[t]<<(18+3*j) for j,t in enumerate(w)) for b,c,w in recs]
                chunks = [packed[i:i+12] for i in range(0,len(packed),12)]
                for i, group in enumerate(chunks):
                    bits = sum(r<<(54*j) for j,r in enumerate(group))
                    f.write(f'  ({len(group)},{bits})' + (',\n' if i+1<len(chunks) else '\n'))
                f.write(']\n\n')
            f.write('end OMA.SemiMagicCubes.WholeSquareArrangementConics\n')


if __name__ == '__main__':
    main()
