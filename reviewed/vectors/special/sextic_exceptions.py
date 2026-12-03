"""Classify the nonconic lines of sextic_complete.cpp's output and test lifting."""
import sys
from itertools import permutations
from cover_census import group, symmetric, act, normalize
from octic_lifts import test, next_digits
from collapsed_product import rref

P=11
D=6
SEED=(1085799,17804915,1640045,190685,17816894,936716,12417635,1771562,12429614)
PERMS=[tuple(3*j+i if tr else 3*i+j for i in r for j in c)
       for tr in (False,True) for r in permutations(range(3)) for c in permutations(range(3))]

def forms(ids):return [[n//P**j%P for j in range(D+1)] for n in ids]
def key(a):return min(normalize(sum((a[i] for i in perm),[]),P) for perm in PERMS)

if __name__=='__main__':
    a=forms(SEED)
    assert len(rref(a,[0]*7,P)[1])==3
    assert test(SEED,P,D)==(58,True)
    assert not next_digits(SEED,P,D)
    if len(sys.argv)>1:
        rows=[forms(tuple(map(int,line.split()))) for line in open(sys.argv[1])]
        assert len(rows)==11
        needed={key(row) for row in rows}
        for g in group(P):
            m=symmetric(g,D,P)
            needed.discard(key([act(m,v,P) for v in a]))
        assert not needed
    print('One rank-six sextic orbit. It lifts modulo 121 and fails modulo 1331.')
