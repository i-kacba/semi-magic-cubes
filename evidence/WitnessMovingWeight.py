#!/usr/bin/env python3
"""The free weight in the two-step R56 chart with retained steps 49 and 7."""

import json
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from math import gcd, lcm
from pathlib import Path
from sys import set_int_max_str_digits

import sympy as sp

from WitnessCubeClassJoin import cube_root
from WitnessFixedStepTriples import SEEDS, move, primitive
from WitnessGapJoin import square
from WitnessRationalSupport import witness
from WitnessRelaxedSteps import conic


HEIGHT = 96
PRIMES = (7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199)


def flip(p):
    a,b = p
    return -b,-a


def chord(p,q,sign):
    if sign[0]:
        q = flip(q)
    a,b = p
    c,d = q[0]-a,q[1]-b
    lead = c**3-d**3
    shift = 3*(a*a*c-b*b*d)
    out = a*lead+c*shift,b*lead+d*shift
    return (flip(out) if sign[1] else out),lead


def rational_chord(p,q,sign):
    out,d = chord(p,q,sign)
    return tuple(x/d for x in out) if d else None


def marks():
    A,B = (r for _,r in move(SEEDS[3056473]))
    X,Y = (sum(A[i]) for i in (0,2))
    U,V = (sum(B[i]) for i in (0,2))
    sec = (V-Y)/(U-X)
    tan = 7*X/Y
    return A,B,sec,tan


def signs(A,B):
    record = json.loads(Path("WitnessRelaxedSteps.scan.jsonl").read_text().splitlines()[-1])["example"]
    assert (record["kept_steps"],record["endpoint"],record["weight"],record["positions"]) == ([0,2],0,"1/2",[0,2])
    (x,y),(u,v) = conic(A,B,0,2,Q(1,2))
    strip = [tuple(map(Q,r)) for r in record["rows"]]
    assert strip[0] == (x,y) and strip[2] == (u,v)
    expected = (tuple(reversed(strip[1])),(Q(record["upper"]),Q(record["lower"])))
    args = (((y,x),(v,u)),((u,x),(v,y)))
    results = [tuple(s for s in product((False,True),repeat=2) if rational_chord(*p,s)==q)
               for p,q in zip(args,expected)]
    assert all(len(s)==1 for s in results)
    return results[0][0],results[1][0]


def chart(m,n):
    L = 7*n*n-m*m
    J = 2*(763*m-2009*n)
    return (238*L+n*J,336*L+n*J,756*L+m*J,770*L+m*J),2*L


def parameters():
    A,B,sec,tan = marks()
    m = sp.Symbol("m")
    (x,y,u,v),d = chart(m,1)
    a,b = (sum(A[i]) for i in (0,2))
    other_slope = sp.cancel((u+v-b*d)/(x+y-a*d))
    t_of_m = sp.cancel((other_slope-sec)/(tan-sec))
    num,den = map(lambda x: sp.Poly(x,m),sp.fraction(t_of_m))
    assert num.degree()<=1 and den.degree()<=1
    # t=(a*m+b)/(c*m+d) implies m=(d*t-b)/(a-c*t).
    vals = [Q(den.nth(0)),-Q(num.nth(0)),-Q(den.nth(1)),Q(num.nth(1))]
    scale = lcm(*(x.denominator for x in vals))
    ints = [int(x*scale) for x in vals]
    common = gcd(*ints)
    matrix = tuple(x//common for x in ints)
    assert matrix[0]*matrix[3]!=matrix[1]*matrix[2]
    return matrix,signs(A,B)


def unscale(m,n,signs):
    (x,y,u,v),d = chart(m,n)
    (rhi,rlo),R = chord((y,x),(v,u),signs[0])
    (chi,clo),C = chord((u,x),(v,y),signs[1])
    return (x*R*C,y*R*C,u*R*C,v*R*C,rlo*C,rhi*C,clo*R,chi*R),d*R*C


def model(summary):
    m = sp.Symbol("m")
    roots,d = unscale(m,1,summary["signs"])
    num = sp.Poly(roots[4]**3+roots[6]**3-roots[0]**3,m)
    den = sp.Poly(d,m)
    content,fs = sp.factor_list(num)
    d_content,d_fs = sp.factor_list(den)
    cube_part = 1
    for p,e in sp.factorint(abs(content)).items():
        cube_part *= p**(e//3)
    divisor = sp.Poly(cube_part,m)
    stripped = sp.Poly(content//cube_part**3,m)
    for f,e in fs:
        divisor *= f**(e//3)
        stripped *= f**(e%3)
    assert num == stripped*divisor**3
    assert num.degree()==42 and stripped.degree()+3*divisor.degree()==42
    summary.update(raw_degree=num.degree(), denominator_root_degree=den.degree(),
                   factors=[(f.degree(),e) for f,e in fs],
                   denominator_factors=[(f.degree(),e) for f,e in d_fs],
                   numerator_content=str(content), denominator_content=str(d_content),
                   residual_coefficients=list(map(int,reversed(stripped.all_coeffs()))),
                   removed_coefficients=list(map(int,reversed(divisor.all_coeffs()))))
    summary["good_primes"] = [p for p in PRIMES
        if (summary["matrix"][0]*summary["matrix"][3]-summary["matrix"][1]*summary["matrix"][2])%p
        and stripped.LC()%p
        and sp.gcd(sp.Poly(stripped,m,modulus=p),sp.Poly(stripped.diff(),m,modulus=p)).degree()==0]


def evaluate(cs,m,n):
    return sum(c*m**i*n**(len(cs)-1-i) for i,c in enumerate(cs))


def points(a,b,summary):
    A,B,C,D = summary["matrix"]
    m,n = A*a+B*b,C*a+D*b
    raw,d = unscale(m,n,summary["signs"])
    if not d:
        return None
    x,y,u,v,r,s,c,e = (Q(z,d) for z in raw)
    W = r**3+c**3-x**3
    N = evaluate(summary["residual_coefficients"],m,n)
    G = evaluate(summary["removed_coefficients"],m,n)
    assert W == Q(N*G**3,d**3)
    if min(x,y,u,v,r,s,c,e,W)<=0:
        return None
    roots = (x,y,u,v,r,s,c,e)
    if len(set(roots))!=8 or W in {z**3 for z in roots}:
        return None
    D0 = y**3-x**3
    assert v**3-u**3==D0 and s**3-r**3==D0 and e**3-c**3==u**3-x**3
    values = ((x**3,y**3,c**3),(u**3,v**3,e**3),(r**3,s**3,W))
    arranged = square(values)
    totals = [sum(row) for row in (*arranged,*zip(*arranged))]
    assert len(set(totals))==1
    z = cube_root(W)
    if z is not None:
        witness(square(((x,y,c),(u,v,e),(r,s,z))))
    return dict(weight=str(Q(a,b)),roots=list(map(str,roots)),ninth=str(W),
                common_sum=str(totals[0]),primitive_roots=primitive(roots))


def old_weights():
    A,B,sec,tan = marks()
    a,b = (sum(A[i]) for i in (0,2))
    original = {Q(1,2),Q(1,3)}
    for w in (Q(1,2),Q(1,3)):
        p,q = conic(B,A,0,2,w)
        t = ((sum(q)-b)/(sum(p)-a)-sec)/(tan-sec)
        original.add(t)
    return original


def scan(summary):
    old = old_weights()
    coeffs = summary["residual_coefficients"]
    A,B,C,D = summary["matrix"]
    primes = summary["good_primes"]
    cubes = {p:{x**3%p for x in range(p)} for p in primes}
    checks = Counter()
    best = None
    survivors = []
    for b in range(2,HEIGHT+1):
        for a in range(1,b):
            if gcd(a,b)!=1 or Q(a,b) in old:
                continue
            checks["parameters"] += 1
            m,n = A*a+B*b,C*a+D*b
            for i,p in enumerate(primes):
                if evaluate(coeffs,m%p,n%p)%p not in cubes[p]:
                    checks[f"prime_{p}"] += 1
                    if best is None or i>best[0]:
                        value = points(a,b,summary)
                        if value is not None:
                            best = i,value
                    break
            else:
                survivors.append(str(Q(a,b)))
                points(a,b,summary)
    print(json.dumps(dict(height=HEIGHT,old_weights=sorted(map(str,old)),checks=checks,
                          survivors=survivors,example=None if best is None else best[1])),flush=True)


def emit(summary):
    A,B,sec,tan = marks()
    a,b = (sum(A[i]) for i in (0,2))
    defs = [
        ("matrix","ℤ × ℤ × ℤ × ℤ",str(tuple(summary["matrix"]))),
        ("residual","List ℤ",str(summary["residual_coefficients"])),
        ("removed","List ℤ",str(summary["removed_coefficients"])),
        ("primes","List ℕ",str(summary["good_primes"])),
        ("masks","List (ℕ × ℕ)",str([(p,sum(1<<r for r in {x**3%p for x in range(p)}))
                                      for p in summary["good_primes"]])),
        ("old","List ℚ","["+",".join(map(str, sorted(old_weights())))+"]"),
        ("a3","ℚ",str(a)),("b3","ℚ",str(b)),("secantSlope","ℚ",str(sec)),
        ("tangentSlope","ℚ",str(tan)),
    ]
    source = "import WitnessMovingWeight\n\n/-! Coefficients of the reduced degree-24 model. -/\n\n"
    source += "namespace OMA.WitnessMovingWeight\n\n"
    source += "\n".join(f"def {name} : {kind} := {value}" for name,kind,value in defs)
    source += "\n\nend OMA.WitnessMovingWeight\n"
    Path("WitnessMovingWeightData.lean").write_text(source)


def main():
    matrix,sign = parameters()
    summary = dict(matrix=matrix,signs=sign)
    model(summary)
    print(json.dumps(summary),flush=True)
    emit(summary)
    scan(summary)


if __name__ == "__main__":
    set_int_max_str_digits(0)
    main()
