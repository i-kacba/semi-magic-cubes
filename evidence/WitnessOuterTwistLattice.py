#!/usr/bin/env python3
"""Find the common half of three marks and test the new outer-gap translates."""

import json
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from sys import argv,set_int_max_str_digits

from cypari2 import Pari
from WitnessBandCosets import division
from WitnessDriftMordellSearch import diamond
from WitnessMovingEdgeTwists import add, multiple, point
from WitnessMovingHalfBands import decode
from WitnessOuterTwistCosets import independent
from WitnessOuterTwistPoints import assess


def main():
    set_int_max_str_digits(0)
    data = [json.loads(s) for s in Path(argv[1]).read_text().splitlines() if s]
    D=Q(12523828672)
    pairs = ((708,2344),(2354,2946),(3812,4080))
    A,B,C=(point(D,Q(a),Q(b)) for a,b in pairs)
    words = {add(multiple(B,n),multiple(C,j)):[n,j] for n,j in diamond(4)}
    for d in data:
        if d["stage"]=="independence" and d["k"]==1:
            S = point(D,*map(Q,d["pair"]))
            print(json.dumps(dict(stage="relation",donor=d["donor"],word=words.get(S),
                                  **({} if S in words else independent(D,(B,C,S))))),flush=True)
    pari=Pari()
    pari.allocatemem(16<<20,128<<20,silent=True)
    halves=division(D,add(A,add(B,C)),2,pari)
    print(json.dumps(dict(stage="triple_half",points=[list(map(str,H)) for H in halves])),flush=True)
    shifts = [("B",B,[1]),("C",C,[2])]
    for i,X in enumerate(halves):
        cuts = independent(D,(A,B,X))
        print(json.dumps(dict(stage="basis",i=i,pair=list(map(str,decode(D,X))),**cuts)),flush=True)
        shifts.append((f"U{i}",X,[1,2]))
    for d in data:
        if d["stage"]!="band":
            continue
        band=d["k"]
        rows=tuple(tuple(map(Q,row)) for row in d["rows"])
        J=Q(d["J"])
        H=C if band==1 else B
        f=dict(D=D,J=J,rows=rows)
        for name,R,bands in shifts:
            if band not in bands:
                continue
            stats=Counter()
            for n,j in diamond(3):
                if not name.startswith("U") and j%2==0:
                    continue
                stats["labels"]+=1
                S=decode(D,add(R,add(multiple(A,n),multiple(H,j))))
                if S is None:
                    stats["pole"]+=1
                else:
                    W=assess(f,S,stats)
                    if W is not None:
                        print(json.dumps(dict(stage="check",band=band,donor=name,word=[n,j],
                                              roots=list(map(str,S)),forced=str(W))),flush=True)
            print(json.dumps(dict(stage="exact",band=band,donor=name,radius=3,stats=stats)),flush=True)


if __name__=="__main__":
    main()
