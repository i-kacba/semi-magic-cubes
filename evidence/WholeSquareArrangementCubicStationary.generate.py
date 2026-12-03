from itertools import product
from math import gcd
import sys

TYPES = {
    1:(1,0,0,0), 2:(0,1,0,0), 3:(1,1,0,0), 4:(0,0,1,0), 6:(0,1,1,0),
    7:(1,2,1,0), 8:(0,0,0,1), 12:(0,0,1,1), 14:(0,1,2,1), 15:(1,3,3,1),
}


def cancel(i, p, q):
    z = [p[i]*y-q[i]*x for x,y in zip(p,q)]
    g = gcd(*z)
    return [v//g for v in z] if g else z


def rows(kinds):
    rows = [[(1 if k in (0,3) else -1)*TYPES[t][d] for k,t in enumerate(kinds)]
            + [int(d == j) for j in range(4)] for d in range(4)]
    n = 0
    for i in range(4):
        found = next((p for p in range(n,4) if rows[p][i]), None)
        if found is None:
            continue
        rows[n], rows[found] = rows[found], rows[n]
        for p in range(4):
            if p != n and rows[p][i]:
                rows[p] = cancel(i, rows[n], rows[p])
        n += 1
    return rows[:n]


def bad(r, kinds):
    support = [i for i in range(4) if r[i]]
    if not support:
        return False
    if all(r[i] > 0 for i in support) or all(r[i] < 0 for i in support):
        return True
    if len(support) == 2:
        i,j = support
        return kinds[i] == kinds[j] and r[i]+r[j] == 0
    return False


def witness(kinds):
    basis = rows(kinds)
    for r in basis:
        if bad(r,kinds):
            return r[4:]
    for p,q in product(basis,repeat=2):
        for i in range(4):
            if p[i] and q[i]:
                r = cancel(i,p,q)
                if bad(r,kinds):
                    return r[4:]
    return None


def pack(t):
    return sum(k << (4*i) for i,k in enumerate(t))


def scan():
    accepted = []
    rejected = {a: [] for a in TYPES}
    for t in product(TYPES,repeat=4):
        a,b,c,d = t
        if (a|d) != (b|c):
            continue
        w = witness(t)
        if w is None:
            accepted.append(t)
        else:
            rejected[a].append((pack(t),w))
    return accepted,rejected


def global_scan(accepted):
    aset = set(accepted)
    pairs = {}
    for r in accepted:
        pairs.setdefault(r[:3],[]).append(r[3])
    triples = []
    cases = 0
    for a,b,d,e in accepted:
        for i,c,f,h in accepted:
            if i != a or f != d:
                continue
            for j,k,g,l in accepted:
                if j != a or k != b:
                    continue
                for m in pairs.get((a,c,g),[]):
                    cases += 1
                    if not all(r in aset for r in ((b,c,e,h),(b,c,l,m),(d,e,g,l),(d,h,g,m),(e,h,l,m))):
                        continue
                    arr = (a,b,c,d,e,h,g,l,m)
                    if any((x&1)==0 for x in arr) and any(x&1 for x in arr) and any((x&8)==0 for x in arr) and any(x&8 for x in arr):
                        triples.append(arr)
    return cases,triples


def print_list(f, name, elements):
    f.write(f'def {name} : List ℕ := [\n')
    for i in range(0,len(elements),12):
        f.write('  '+','.join(map(str,elements[i:i+12]))+(',' if i+12<len(elements) else '')+'\n')
    f.write(']\n\n')


def main():
    accepted,rejected = scan()
    count,triples = global_scan(accepted)
    print('Local allowed:',len(accepted),'certificates:',sum(map(len,rejected.values())))
    print('Anchored joins:',count,'survivors:',len(triples),triples[:5])
    if len(sys.argv)>1:
        with open(sys.argv[1],'w') as f:
            f.write('import Mathlib\n\nnamespace OMA.SemiMagicCubes.WholeSquareArrangementCubicStationary\n\n')
            print_list(f,'localPatterns',list(map(pack,accepted)))
            for k, table in rejected.items():
                # Store the four signed weights with one offset. Each has absolute value at most 18.
                assert all(-31 <= w <= 31 for _,ws in table for w in ws)
                save = [key+sum((w+31)<<(16+6*i) for i,w in enumerate(ws)) for key,ws in table]
                print_list(f,f'bad{k}',save)
            f.write('end OMA.SemiMagicCubes.WholeSquareArrangementCubicStationary\n')


if __name__ == '__main__':
    main()
