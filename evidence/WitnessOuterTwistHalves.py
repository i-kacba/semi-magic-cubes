#!/usr/bin/env python3
"""Halve the surviving outer-generator parity direction and test the enlarged coset."""

from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as Q
import io
import json
from pathlib import Path
from sys import argv,set_int_max_str_digits

from cypari2 import Pari
from WitnessBandCosets import division
from WitnessBandCosetCRT import full, exact_intersection, prime_places
from WitnessDriftMordellSearch import diamond
from WitnessMovingEdgeTwists import add, multiple, point
from WitnessMovingHalfBands import decode
from WitnessOuterTwistCosets import independent
from WitnessOuterTwistPoints import assess


def main():
    set_int_max_str_digits(0)
    data = [json.loads(s) for s in Path(argv[1]).read_text().splitlines()]
    pari = Pari()
    pari.allocatemem(16<<20,128<<20,silent=True)
    for d in data:
        if d["stage"]!="band":
            continue
        band = d["k"]
        D,J = Q(d["D"]),Q(d["J"])
        rows = tuple(tuple(map(Q,row)) for row in d["rows"])
        Ps = tuple(point(D,r[0],r[2]) for r in rows)
        R = point(D,Q(2354),Q(2946))
        ind = independent(D,(*Ps,R))
        unresolved, = ind["remaining"]
        i = {1:0,2:1}[unresolved]
        halves = division(D,Ps[i],2,pari)
        print(json.dumps(dict(stage="division",band=band,mark=i,
                              points=[list(map(str,H)) for H in halves])),flush=True)
        for H in halves:
            assert add(H,H)==Ps[i]
            P = Ps[1-i]
            ind = independent(D,(P,H,R))
            print(json.dumps(dict(stage="saturation",band=band,roots=list(map(str,decode(D,H))),
                                  **ind)),flush=True)
            places = list(prime_places(D,J,(P,H,R)))
            buf=io.StringIO()
            with redirect_stdout(buf):
                M,N,live,used=full(places)
                exact=exact_intersection(places,used)
            steps=[json.loads(s) for s in buf.getvalue().splitlines()]
            print(json.dumps(dict(stage="projective",band=band,period=[M,N],survivors=len(live),
                                  exact_survivors=len(exact),steps=steps)),flush=True)
            # The odd coefficient of H selects the new half of the enlarged coset.
            f=dict(D=D,J=J,rows=rows)
            stats=Counter()
            for n,j in diamond(3):
                if j%2==0:
                    continue
                stats["labels"]+=1
                X = add(R,add(multiple(P,n),multiple(H,j)))
                pair=decode(D,X)
                if pair is None:
                    stats["pole"]+=1
                else:
                    W=assess(f,pair,stats)
                    if W is not None:
                        print(json.dumps(dict(stage="check",band=band,word=[n,j],
                                              roots=list(map(str,pair)),forced=str(W))),flush=True)
            print(json.dumps(dict(stage="exact",band=band,radius=3,stats=stats)),flush=True)


if __name__=="__main__":
    main()
