#!/usr/bin/env python3
"""Join centered rectangles from the Narayanan–Reznick sextic identities."""

import json
from itertools import combinations
from math import gcd
from pathlib import Path

from WitnessFermatCycle import Q, cube_root
from WitnessRationalSupport import witness


HEIGHT = 12


def signed_templates(m,n,p,q):
    p2,pq,q2 = p*p,p*q,q*q
    P = (m**3+n**3)*n
    M = (2*m**3-n**3)*n
    N = m*(m**3-2*n**3)
    L = m*(m**3+n**3)
    A = L*p2-N*pq+N*q2
    B = P*p2+M*pq-M*q2
    C = N*p2-N*pq+L*q2
    D = M*p2-M*pq-P*q2
    U = -P*p2+(M+2*P)*pq-P*q2
    V = L*p2+(N-2*L)*pq+L*q2
    return [(B,C,D,-A),(D,C,-U,-V),(-B,A,-U,-V)]


def edges(m,n,p,q):
    rectangles = 0
    out = []
    for template in signed_templates(m,n,p,q):
        assert sum(t**3 for t in template) == 0
        pos = [t for t in template if t>0]
        neg = [-t for t in template if t<0]
        if len(pos)!=2 or len(neg)!=2 or len(set(pos+neg))!=4:
            continue
        rectangles += 1
        for diag, adjacent in ((pos,neg),(neg,pos)):
            for center, opposite in (diag,diag[::-1]):
                for u,v in (adjacent,adjacent[::-1]):
                    out.append((Q(u,center),Q(v,center),Q(opposite,center)))
    return rectangles,out


def try_grid(u0,u1,v0,v1,w00,w01,w10,w11):
    A = ((Q(1),v0,v1),(u0,w00,w01),(u1,w10,w11))
    if len(set(sum(A,()))) != 9 or min(sum(A,())) <= 0:
        return False
    cube = [[x**3 for x in line] for line in A]
    assert all(cube[i][j]+1==cube[i][0]+cube[0][j] for i in range(3) for j in range(3))
    witness(tuple(tuple(A[(1-i-j)%3][(i-j+2)%3] for j in range(3)) for i in range(3)))


def run():
    rows = {}
    cols = {}
    parameters = rectangles = oriented = 0
    scopes = []
    for m in range(2,5):
        for n in range(1,m):
            if gcd(m,n)!=1:
                continue
            for p in range(1,HEIGHT+1):
                stats = [0,0,0]
                for q in range(-HEIGHT,HEIGHT+1):
                    if gcd(p,abs(q))!=1:
                        continue
                    count, opened = edges(m,n,p,q)
                    for u,v,w in opened:
                        assert w**3+1==u**3+v**3
                        row = rows.setdefault(u,{})
                        assert row.setdefault(v,w)==w
                        cols.setdefault(v,set()).add(u)
                    stats[0] += 1
                    stats[1] += count
                    stats[2] += len(opened)
                parameters += stats[0]
                rectangles += stats[1]
                oriented += stats[2]
                scopes.append([m,n,p,*stats])
    graph = [[str(u),[[str(v),str(w)] for v,w in sorted(row.items())]] for u,row in sorted(rows.items())]
    Path("WitnessTaxicabGraph.data.json").write_text(json.dumps(dict(scopes=scopes,graph=graph))+"\n")
    shared = {}
    cycles = 0
    for v in sorted(cols):
        for u0,u1 in combinations(sorted(cols[v]),2):
            earlier = shared.setdefault((u0,u1),[])
            for vv in earlier:
                cycles += 1
                try_grid(u0,u1,v,vv,rows[u0][v],rows[u0][vv],rows[u1][v],rows[u1][vv])
            earlier.append(v)
    open_paths = sum((len(row)-1)*(len(cols[v])-1) for row in rows.values() for v in row)
    print(json.dumps(dict(parameters=parameters,rectangles=rectangles,oriented=oriented,
                          rows=len(rows),edges=sum(map(len,rows.values())),cycles=cycles,
                          three_edge_paths=open_paths,max_degree=max(map(len,rows.values()),default=0))),
          flush=True)


if __name__ == "__main__":
    run()
