#!/usr/bin/env python3
"""Emit bounded cube-class certificates from the R46 input files."""

import argparse
import json
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessCubeClassJoin import add, cube_root, from_grid, marked_grids, reflect, signature, source_lines


def write(module, body):
    Path(module + '.lean').write_text(body)


def make_marks(rows):
    for row in rows:
        for i,j in combinations(range(len(row)),2):
            yield row[i],row[j],row[3-i-j] if len(row) == 3 else None


def group(marks):
    classes = defaultdict(list)
    for n,(x,y,_) in enumerate(marks):
        D = y**3-x**3
        for d, group in classes[signature(D)]:
            scale = cube_root(Q(d,D))
            if scale is not None:
                group.append((n,scale))
                break
        else:
            classes[signature(D)].append((D,[(n,Q(1))]))
    return classes


def qlean(q):
    return f'({q.numerator}/{q.denominator})' if q.denominator != 1 else str(q.numerator)


def main():
    grids = list(marked_grids())
    rows = list(source_lines()) + [line for _,grid in grids for line in from_grid(grid)]
    marks = list(make_marks(rows))
    groups = group(marks)
    extra = []
    cross_names = 0
    labels = [f'R44-{i}' for i in range(59)]+[n for n,_ in grids for _ in range(6)]
    mark_names = [n for n,row in zip(labels,rows,strict=True) for _ in combinations(row,2)]
    for bucket in groups.values():
        for D, members in bucket:
            P = {(s*marks[i][1],s*marks[i][0]) for i,s in members}
            expected = {( (s*marks[i][1],s*marks[i][0]),(s*marks[i][2])**3-(s*marks[i][0])**3)
                        for i,s in members if marks[i][2] is not None}
            if len({mark_names[i] for i,s in members}) > 1 and len(P)>1:
                cross_names += 1
            for p,q in combinations(sorted(P),2):
                for t in (q,reflect(q)):
                    r = add(p,t)
                    if r is None:
                        continue
                    for z in (r,reflect(r)):
                        if min(z)<=0:
                            continue
                        for e in {e for _,e in expected}:
                            f = z[1]**3+e
                            if f > 0 and cube_root(f) is not None and (z,e) not in expected:
                                extra.append((str(D),str(z),str(e)))
    print(json.dumps(dict(buckets=len(groups),collisions=sum(len(b)>1 for b in groups.values()),
                          cross_names=cross_names,global_only_returns=len(set(extra)),examples=extra[:3])),flush=True)
    out = ['import WitnessCubeClassJoin', '', '/-! The 68 positive marked grids, with zero at the open cell. -/', 'namespace OMA.WitnessCubeClassJoin.Data', '',
           'def controls : List (Fin 3 → Fin 3 → ℕ) := [']
    for name,G in grids:
        q = [[Q(x) if x is not None else Q(0) for x in line] for line in G]
        den = lcm(*(x.denominator for line in q for x in line))
        root = [[int(den*x) for x in line] for line in q]
        out.append('  !['+','.join('!['+','.join(map(str,line))+']' for line in root)+f'], -- {name}')
    out += [']', '', 'end OMA.WitnessCubeClassJoin.Data', '']
    write('WitnessCubeClassJoinControls','\n'.join(out))
    encoded = []
    for sig,bucket in sorted(groups.items()):
        key = 0
        for v,u in sig:
            key = key*300+100*v+u
        encoded += [(key,D,mem) for D,mem in bucket]
    jfile = Path('WitnessCubeClassJoin.groups.jsonl')
    with jfile.open('w') as stream:
        for key,D,mem in encoded:
            print(json.dumps(dict(key=str(key),gap=str(D),members=[[i,str(s)] for i,s in mem])),file=stream)


def blocks():
    rows = list(source_lines()) + [line for _,grid in marked_grids() for line in from_grid(grid)]
    marks = list(make_marks(rows))
    groups = [json.loads(line) for line in Path('WitnessCubeClassJoin.groups.jsonl').read_text().splitlines()]
    for i, start in enumerate(range(0,len(groups),40)):
        body = ['import WitnessCubeClassJoinScope', '', '/-! A block of the ordered cube classes. -/', '',
                'namespace OMA.WitnessCubeClassJoin.Data', '', f'def block{i} : List Group := [']
        for data in groups[start:start+40]:
            members = []
            for n,s in data['members']:
                x,y,z = marks[n]
                last = 'none' if z is None else f'some {z}'
                members.append(f'⟨{n}, {qlean(Q(s))}, ⟨{x}, {y}, {last}⟩⟩')
            body.append(f"  ⟨{data['key']}, {data['gap']}, [" + ', '.join(members) + ']⟩,')
        body += [']', '', 'set_option maxHeartbeats 0 in', 'set_option maxRecDepth 8192 in',
                 f'theorem checked{i} : block{i}.all (fun g => valid g && exhausted g) = true := by',
                 '  decide +kernel', '', 'end OMA.WitnessCubeClassJoin.Data', '',
                 f'#print axioms OMA.WitnessCubeClassJoin.Data.checked{i}', '']
        write(f'WitnessCubeClassJoinBlock{i}','\n'.join(body))


if __name__ == '__main__':
    set_int_max_str_digits(0)
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--blocks',action='store_true')
    if cli.parse_args().blocks:
        blocks()
    else:
        main()
