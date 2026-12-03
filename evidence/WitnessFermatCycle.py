#!/usr/bin/env python3
"""Exact four-cycle experiments at the two R16 triples of cube sum one."""

import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import gcd, isqrt, lcm
from pathlib import Path

from cypari2 import Pari

pari = Pari()
SCALE = 9979560
A = Q(1,2)
ROW = (Q(2,3), Q(5,6))
COL = (Q(4381019,SCALE), Q(9226981,SCALE))


def point(u,v):
    t=u**3+v**3
    x=12*t/(u+v)
    y=36*t*(u-v)/(u+v)
    assert y*y==x**3-432*t*t
    return x,y


def add(P,Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x,y=P; u,v=Q
    if x==u and y==-v:
        return None
    m=3*x*x/(2*y) if x==u else (v-y)/(u-x)
    a=m*m-x-u
    return a,m*(x-a)-y


def multiples(P,h):
    R={0:None}
    for m in range(1,h+1):
        R[m]=add(R[m-1],P)
        R[-m]=None if R[m] is None else (R[m][0],-R[m][1])
    return R


def root_pair(t,M):
    if M is None or M[0]==0:
        return None
    x,y=M
    u,v=(36*t+y)/(6*x),(36*t-y)/(6*x)
    assert u**3+v**3==t
    return u,v


def marked_section(z,other,h):
    t=1-z**3
    assert A**3+other**3==t
    P,T=point(A,other),point(Q(1),-z)
    pp,tt=multiples(P,h),multiples(T,h)
    rows={}
    for m,n in product(pp,tt):
        uv=root_pair(t,add(pp[m],tt[n]))
        if uv is not None and min(uv)>0:
            rows.setdefault(uv,[]).append((m,n))
    return rows


def cube_root(v):
    if v < 0:
        return None
    n,d=v.numerator,v.denominator
    u,w=int(pari.sqrtnint(n,3)),int(pari.sqrtnint(d,3))
    return Q(u,w) if u**3==n and w**3==d else None


def finish(b,c,d,g,e,f,h):
    roots=(A,b,c,d,e,f,g,h)
    if min(roots)<=0 or len(set(roots)) != 8:
        return False
    corner=e**3+d**3-c**3
    if corner<=0 or corner in (u**3 for u in roots):
        return False
    bottom=cube_root(corner)
    if bottom is not None:
        raw=(A,b,c,d,e,f,g,h,bottom)
        q=lcm(*(x.denominator for x in raw))
        roots=[int(q*x) for x in raw]
        g0=gcd(*roots)
        roots=[x//g0 for x in roots]
        grid=[roots[k:k+3] for k in (0,3,6)]
        sums=[sum(x**3 for x in row) for row in [*grid,*zip(*grid)]]
        assert min(roots)>0 and len(set(roots))==9 and len(set(sums))==1
        print(json.dumps(dict(witness_original_roots=grid,sum=sums[0])),flush=True)
        raise SystemExit(80)
    print(json.dumps(dict(positive_eight=True,roots=list(map(str,roots)),corner=str(corner))),flush=True)
    return True


def lattice(bound):
    rs=[marked_section(z,ROW[1-i],bound) for i,z in enumerate(ROW)]
    cs=[marked_section(z,COL[1-j],bound) for j,z in enumerate(COL)]
    for i,b in enumerate(ROW):
        for j,d in enumerate(COL):
            R,C=rs[i],cs[j]
            right={e:(f, disps) for (e,f),disps in C.items()}
            matches=[]
            for (e,h),u in R.items():
                if e in right:
                    f,v=right[e]
                    ok=finish(b,ROW[1-i],d,COL[1-j],e,f,h)
                    matches.append(dict(e_is_anchor=e==A, row_coeff=u, column_coeff=v, eight=ok))
            print(json.dumps(dict(row=i,column=j,positive_pair_counts=[len(R),len(C)],matches=matches)),flush=True)


def equal_residue_search():
    from witness_fixed_sum_cert import factor_dict, lean_divs
    a,b,c,d,g=(int(SCALE*z) for z in (A,*ROW,*COL))
    D=b**3-d**3
    divisors=lean_divs(sorted(factor_dict(D).items()))
    B=int(pari.sqrtnint(D,3))
    tested=solutions=intersections=live=0
    pset=[7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199]
    cr={p:{r**3%p for r in range(p)} for p in pset}
    uncovered=[]
    for s in divisors:
        N=D//s
        for k in range(1,isqrt(B//s)+1):
            tested+=1
            gap=k**3*s
            h=(isqrt(max(0,12*N-3*gap*gap))-3*gap)//6
            if h<=0 or 3*h*h+3*gap*h+gap*gap!=N:
                continue
            f=h+gap
            solutions+=1
            E=(k*SCALE)**3-(k*d)**3-f**3
            if E <= 0:
                continue
            if any(E%p not in residues for p,residues in cr.items()):
                continue
            e=int(pari.sqrtnint(E,3))
            if e**3!=E:
                uncovered.append((s,k,f,h,E,e))
                continue
            intersections+=1
            Q0=Q(k*SCALE)
            ok=finish(*ROW,*COL,Q(e)/Q0,Q(f)/Q0,Q(h)/Q0)
            live+=ok
            print(json.dumps(dict(gap_factor=s,scale=k,e=e,f=f,h=h,positive_eight=ok)),flush=True)
    print(json.dumps(dict(divisors=len(divisors),tested=tested,difference_pairs=solutions,
                          intersections=intersections,positive_eight=live,extra_intervals=uncovered)),flush=True)


def integral_certificate(path):
    from witness_fixed_sum_cert import certificate
    u,v=(int(SCALE*z) for z in ROW)
    w,z=(int(SCALE*x) for x in COL)
    theorem, info=certificate('FermatAnchor',u,v,w,z)
    header='import WitnessFixedSumFactor\n\nnamespace OMA.WitnessFermatCycle\nopen OMA.WitnessFixedSum\n\n'
    footer='\nend OMA.WitnessFermatCycle\n\n'
    for name in ('no_square_FermatAnchor','official_no_FermatAnchor'):
        footer += f'#print axioms OMA.WitnessFermatCycle.{name}\n'
    path.write_text(header+theorem+footer)
    print(json.dumps(info),flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bound',type=int,default=5)
    parser.add_argument('--integral-lean',type=Path)
    parser.add_argument('--equal-residue',action='store_true')
    args=parser.parse_args()
    if args.integral_lean:
        integral_certificate(args.integral_lean)
    elif args.equal_residue:
        equal_residue_search()
    else:
        lattice(args.bound)


if __name__=='__main__':
    main()
