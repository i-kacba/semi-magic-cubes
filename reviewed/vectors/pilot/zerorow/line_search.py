"""Find small positive rational Fermat lines in the prescribed cubic fields."""
from csv import DictReader
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
with (HERE.parent/'zeroaxis/sextic.csv').open() as f:
    ds = [int(r['d']) for r in DictReader(f) if int(r['rank']) >= 2 and r['unconditional']=='1']
def squarefree(d):
    for i in range(2,isqrt(abs(d))+1):
        while d % (i*i)==0: d //= i*i
    return d
classes = sorted(set(map(squarefree,ds)))
print('lines=[\\')
rows = []
for a,b,c in combinations(range(1,111),3):
    if gcd(gcd(a,b),c)!=1: continue
    A,B,C=a**3,b**3,c**3
    disc=(A+B-C)**2-4*A*B
    for sf in classes:
        if disc*sf>0 and disc%sf==0 and isqrt(disc//sf)**2==disc//sf:
            rows.append(f'[{sf},{a},{b},{c}]')
print(',\\\n'.join(rows)+'];')
