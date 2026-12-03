#!/usr/bin/env python3
"""Join marked four-cycles after exact normalization of their common sums."""

import json
from collections import Counter, defaultdict
from itertools import chain
from math import lcm, prod
from pathlib import Path
from sys import set_int_max_str_digits

from WitnessFermatCycle import Q
from WitnessRationalSupport import find_trade, four_cycles, full_lines, peeled_roster
from witness_fixed_sum_cert import factor_dict, pari


def marked_grid(roots):
    a,b,c,d,e,f,g,h = roots
    return ((None,a,b),(c,d,e),(f,g,h))


def read_inputs():
    archive = Path("witness_fixed_sum.eight_cube.jsonl")
    for i, line in enumerate(archive.read_text().splitlines(),1):
        data = json.loads(line)
        grid = data["square_roots"]
        assert grid[0][0] is None
        yield f"archive:{i}", int(data["S"]), tuple(x for x in chain.from_iterable(grid) if x is not None)
    yield "Boyer:published", 241801435, (72,178,115,162,618,165,619,51)
    yield "rank-two:R21", 549215659, (115,165,72,678,619,178,618,675)
    for line in Path("WitnessVaryingTrades.enriched.jsonl").read_text().splitlines():
        data = json.loads(line)
        control = data["control"]
        roots = tuple(map(Q, control["roots"]))
        d = lcm(*(x.denominator for x in roots))
        S = Q(control["sum"])*d**3
        assert S.denominator == 1
        yield "R24:"+data["seed"], int(S), tuple(int(x*d) for x in roots)


def cube_class(S):
    F = factor_dict(S)
    k = prod(p**(e//3) for p,e in F.items())
    d = prod(p**(e%3) for p,e in F.items())
    assert d*k**3 == S
    return d,k


def signature(d, primes):
    sig = 0
    for p in primes:
        sig = 65536*sig + pow(d,(p-1)//3,p)
    return sig


def separating_primes(groups):
    primes = []
    p = 20000
    keys = [0]*len(groups)
    while len(set(keys)) != len(groups):
        p = int(pari.nextprime(p+1))
        if p%3 != 1 or any(d%p == 0 for d in groups):
            continue
        primes.append(p)
        keys = [65536*k+pow(d,(p-1)//3,p) for k,d in zip(keys,groups)]
    return primes


def run():
    by_class = defaultdict(list)
    for source,S,roots in read_inputs():
        assert len(roots) == len(set(roots)) == 8 and min(roots) > 0
        assert all(sum(x**3 for x in E) == S for E in full_lines(marked_grid(roots)))
        d,k = cube_class(S)
        by_class[d].append((source,S,k,roots))
    primes = separating_primes(by_class)
    groups = sorted(by_class.items(),key=lambda item: signature(item[0],primes))
    cases = []
    histogram = Counter()
    multi_rosters = []
    for d,entries in groups:
        cycles = defaultdict(list)
        for source,S,k,roots in entries:
            grid = marked_grid(tuple(Q(x,k) for x in roots))
            key = tuple(sorted(full_lines(grid)))
            assert len(key) == 4 and all(sum(x**3 for x in E) == d for E in key)
            cycles[key].append(source)
        histogram[len(cycles)] += 1
        edges = set(chain.from_iterable(cycles))
        peeled,core = peeled_roster(edges)
        find_trade(core)
        if len(cycles) > 1:
            base_supports = {frozenset(str(x) for x in chain.from_iterable(cycle))
                             for cycle in cycles}
            cycle_count, eight = four_cycles(Q(d),edges)
            new_eight = [c for c in eight if frozenset(c["roots"]) not in base_supports]
            row = dict(sum=d, inputs=[(s,k) for s,_,k,_ in entries], independent=len(cycles),
                       lines=len(edges), core=len(core), four_cycles=cycle_count, new_eight=new_eight)
            cases.append(row)
            multi_rosters.append([d,[list(map(str,e)) for e in peeled+core],len(peeled)])
    print(json.dumps(dict(inputs=sum(map(len,by_class.values())), classes=len(groups),
                          histogram=histogram, primes=primes, multi=cases)),flush=True)
    Path("WitnessCommonSumJoin.input.json").write_text(json.dumps(groups)+"\n")
    Path("WitnessCommonSumJoin.multi.json").write_text(json.dumps(multi_rosters)+"\n")


if __name__ == "__main__":
    set_int_max_str_digits(0)
    run()
