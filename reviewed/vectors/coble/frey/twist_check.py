"""Multiplicity of positive unordered primitive triples on a common sixth-power twist."""
from itertools import combinations_with_replacement
from math import gcd
from collections import Counter, defaultdict
import sys
from level_check import primerange


def survey(bound):
    groups=defaultdict(list)
    powers=[p**6 for p in primerange(2,2*bound+1)]
    for a,b,c in combinations_with_replacement(range(1,bound+1),3):
        if gcd(gcd(a,b),c)>1:
            continue
        A,B,C=a**3,b**3,c**3
        D=(A+B-C)**2-4*A*B
        assert D
        for q in powers:
            if q>abs(D):
                break
            while D%q==0:
                D//=q
        groups[D].append((a,b,c))
    counts=Counter(map(len,groups.values()))
    print('bound, multiplicities',bound,sorted(counts.items()))
    m=max(counts)
    print('example',next((d,rows) for d,rows in groups.items() if len(rows)==m))


if __name__=='__main__':
    survey(int(sys.argv[1]) if len(sys.argv)>1 else 60)
