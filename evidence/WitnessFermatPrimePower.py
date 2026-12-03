#!/usr/bin/env python3
"""Six signed-gap searches at the Fermat edge, with k³ dividing the selected gap."""

from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import argparse
import json

from witness_fixed_sum_cert import factor_dict, lean_divs, pratt_chain, pairs, chain_text, pari

L = 9979560
A, B, C = 4989780, 6653040, 8316300
D, G = 4381019, 9226981
OFFSETS = (0, C**3-D**3, L**3-B**3, L**3-D**3)
EDGES = tuple(combinations(range(4),2))


def exact_cube(x):
    if x == 0:
        return 0
    root=int(pari.sqrtnint(abs(x),3))*(-1 if x<0 else 1)
    return root if root**3==x else None


def finish(k, edge, x, y):
    u,v=edge
    e3=x**3+k**3*OFFSETS[u]
    signed=[e3-k**3*t for t in OFFSETS]
    unknowns=[signed[0],signed[1],-signed[2],-signed[3]]
    if min(unknowns)<=0:
        return 'some cell nonpositive'
    known=[(k*z)**3 for z in (A,B,C,D,G)]
    if len(set(known+unknowns))<9:
        return 'repeated cell'
    cubes=[exact_cube(t) for t in unknowns]
    if None not in cubes:
        e,i,h,f=cubes
        raw=(k*A,k*B,k*C,k*D,e,f,k*G,h,i)
        common=gcd(*raw)
        a=[v//common for v in raw]
        grid=[a[:3],a[3:6],a[6:]]
        totals=[sum(t**3 for t in r) for r in [*grid,*zip(*grid)]]
        assert min(a)>0 and len(set(a))==9 and len(set(totals))==1
        print(json.dumps(dict(witness_original_roots=grid,sum=totals[0],scale=k,edge=edge)),flush=True)
        raise SystemExit(80)
    if cubes.count(None)==1:
        print(json.dumps(dict(anchor_eight=True,scale=k,edge=edge,cells=unknowns,roots=cubes)),flush=True)
    return {'unknown_cube_values':unknowns, 'cube_roots':cubes}


def edge_data(edge):
    u,v=edge
    n=OFFSETS[v]-OFFSETS[u]
    fs=sorted(factor_dict(n).items())
    hi=int(pari.sqrtnint(4*n,3))
    return n,fs,hi


def search(edge):
    n,fs,hi=edge_data(edge)
    rows=[]; iterations=0
    for s in lean_divs(fs):
        q=n//s
        for k in range(7,isqrt(hi//s)+1,6):
            iterations+=1
            a=k**3*s
            disc=12*q-3*a*a
            if disc<0:
                continue
            r=isqrt(disc)
            if r*r!=disc:
                continue
            for w in {r,-r}:
                if (w-3*a)%6:
                    continue
                y=(w-3*a)//6
                x=y+a
                assert x**3-y**3==k**3*n
                if (x>0)!=(edge[0]<2) or (y>0)!=(edge[1]<2) or x==0 or y==0:
                    continue
                rows.append(dict(k=k,s=s,X=x,Y=y,status=finish(k,edge,x,y)))
    print(json.dumps(dict(edge=edge,gap=n,factors=fs,cap=hi,divisors=len(lean_divs(fs)),
                          trials=iterations,solutions=rows)),flush=True)
    return rows


def generate(path):
    facts=[edge_data(e) for e in EDGES]
    chain=pratt_chain({p for _,fs,_ in facts for p,_ in fs if p!=2})
    rows=['import WitnessFermatPrimePowerArithmetic','','namespace OMA.WitnessFermatCycle',
          'open OMA.WitnessFixedSum','','/-! Exact divisor certificates for the six signed gaps. -/','',
          'def anchorPrimeChain : List (ℕ × ℕ × List (ℕ × ℕ)) :=',f'  {chain_text(chain)}','',
          'theorem anchorPrimeChain_ok : prattChain [2] anchorPrimeChain = true := by decide +kernel','']
    for j,(n,fs,hi) in enumerate(facts):
        u,v=EDGES[j]
        rows += [f'def factor{j} : List (ℕ × ℕ) := {pairs(fs)}',
                 f'theorem factor{j}_ok : prodPow factor{j} = {n} ∧',
                 f'    factor{j}.all (fun t => t.1 == 2 || anchorPrimeChain.any (fun c => c.1 == t.1)) = true := by decide +kernel',
                 'set_option maxHeartbeats 0 in', 'set_option maxRecDepth 100000 in',
                 f'theorem check{j} : checkSignedGap {n} {hi} factor{j} {str(u<2).lower()} {str(v<2).lower()} = true := by decide +kernel','']
    rows += ['end OMA.WitnessFermatCycle','']
    rows += [f'#print axioms OMA.WitnessFermatCycle.check{j}' for j in range(len(facts))]
    path.write_text('\n'.join(rows))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate',type=Path)
    args=parser.parse_args()
    for edge in EDGES:
        search(edge)
    if args.generate:
        generate(args.generate)


if __name__=='__main__':
    main()
