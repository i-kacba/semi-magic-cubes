#!/usr/bin/env python3
"""Certify independence on the fertile R89 outer twists and search donor cosets."""

from contextlib import redirect_stdout
from fractions import Fraction as Q
import io
from itertools import product
import json
from math import isqrt
from pathlib import Path
from sys import argv,set_int_max_str_digits

from WitnessBandCosets import red
from WitnessBandCosetCRT import full, exact_intersection, prime_places
from WitnessCubeClassJoin import cube_root
from WitnessDriftMordellSearch import local_add,diamond
from WitnessMovingEdgeTwists import add, multiple, point
from WitnessMovingHalfBands import decode
from WitnessOuterTwistPoints import assess
from collections import Counter


def support2(D,places):
    for p in places:
        if not D%p:
            continue
        residues={}
        for y in range(p):
            residues.setdefault(y*y%p,[]).append(y)
        pts=[None,*((x,y) for x in range(p) for y in residues.get((x**3-432*D**2)%p,()))]
        yield p, len(pts), {local_add(U,U,p) for U in pts}


def independent(D,R):
    masks = set(range(1,8))
    certs=[]
    even_torsion_prohibited=None
    places=[p for p in range(5,500) if all(p%d for d in range(2,isqrt(p)+1))]
    for p,size,image in support2(D,places):
        if size%2:
            even_torsion_prohibited=p
        Pts=[red(U,p) for U in R]
        gone=[]
        for mask in sorted(masks):
            q=None
            for i,S in enumerate(Pts):
                if mask>>i&1:
                    q=local_add(q,S,p)
            if q not in image:
                gone.append(mask)
        if gone:
            certs.append((p,gone))
            masks.difference_update(gone)
        if not masks and even_torsion_prohibited:
            break
    return dict(cuts=certs,remaining=sorted(masks),odd_order_prime=even_torsion_prohibited)


def exact_trials(f,R,marks,index):
    D,J = f["D"],f["J"]
    P,Q2=marks
    stats=Counter()
    for n,j in diamond(2):
        X=add(R,add(multiple(P,n),multiple(Q2,j)))
        pair=decode(D,X)
        if pair is None:
            stats["pole"]+=1
            continue
        W=assess(f,pair,stats)
        if W is not None:
            print(json.dumps(dict(stage="check",band=f["k"],donor=index,word=[n,j],
                                  pair=list(map(str,pair)),forced=str(W))),flush=True)
    return stats


def main():
    set_int_max_str_digits(0)
    data=[json.loads(line) for line in Path(argv[1]).read_text().splitlines()]
    for d in data:
        if not d["hits"]:
            continue
        D0=Q(2344**3-708**3)
        scale=cube_root(D0/Q(d["D"]))
        assert scale is not None
        rows=tuple(tuple(Q(x)*scale for x in r) for r in d["rows"])
        J=rows[0][1]**3-rows[0][0]**3
        assert J==rows[1][1]**3-rows[1][0]**3
        f=dict(k=d["k"],rows=rows,D=D0,J=J)
        print(json.dumps(dict(stage="band",k=d["k"],D=str(D0),J=str(J),rows=[list(map(str,r)) for r in rows])),flush=True)
        P,Q2=(point(D0,r[0],r[2]) for r in rows)
        options = []
        for i,h in enumerate(d["hits"]):
            s=tuple(Q(x)*scale for x in h["pair"])
            R=point(D0,*s)
            ind=independent(D0,(P,Q2,R))
            print(json.dumps(dict(stage="independence",k=d["k"],donor=i,pair=list(map(str,s)),**ind)),flush=True)
            dataSize = sum(x.numerator.bit_length()+x.denominator.bit_length() for x in s)
            options.append((bool(ind["remaining"]),dataSize,i,R))
        _,_,i,R = min(options)
        places=list(prime_places(D0,J,(P,Q2,R)))
        buf=io.StringIO()
        with redirect_stdout(buf):
            M,N,live,used=full(places)
            exact=exact_intersection(places,used)
        print(json.dumps(dict(stage="projective",k=d["k"],donor=i,period=[M,N],survivors=len(live),
                              exact_survivors=len(exact),steps=[json.loads(s) for s in buf.getvalue().splitlines()])),flush=True)
        if live:
            stats=exact_trials(f,R,(P,Q2),i)
            print(json.dumps(dict(stage="exact",k=d["k"],donor=i,radius=2,stats=stats)),flush=True)


if __name__=="__main__":
    main()
