"""Check pilot coverage and independently replay decisive paired projections."""
import csv
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
import run
import sieve


def read(name):
    with (run.ROOT/name).open() as source:
        return list(csv.DictReader(source))


def positive_square(q):
    return q>0 and isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator


def compatible_pairs(rows, previous=()):
    if not rows:
        return True
    p,n,residues=rows[0]
    for z in residues:
        if all(sieve.project_pair(z,gcd(n,m))==sieve.project_pair(y,gcd(n,m)) for m,y in previous):
            if compatible_pairs(rows[1:],(*previous,(n,z))):
                return True
    return False


dirs, classes, remaining=map(read,('direction-results.csv','classes.csv','remaining.csv'))
keys=[(r['d'],r['direction']) for r in dirs]
assert keys==[(r['d'],r['direction']) for r in run.data()]
assert len(set(keys))==len(keys)
assert {r['d'] for r in dirs}=={r['d'] for r in classes}
assert len(classes)==222 and len(dirs)==348
assert [r['d'] for r in classes if not r['status'].startswith('excluded')]==[r['d'] for r in remaining]
paired=0
for r in dirs:
    assert positive_square(Fraction(int(r['field_discriminant']),-3*int(r['d']))),r
    assert r['root_number'] in ('1','-1'),r
    status=r['status']
    if status.startswith('excluded'):
        assert r['certainty']=='PROVEN'
    if status=='excluded by rank zero':
        assert int(r['rank_upper'])==0 and ('0' in (r['rank_upper_2'],r['rank_upper_3']))
    if r['rank_upper']==r['rank_lower']=='1' and r['kind']=='S3':
        assert run.record(r,'one') or run.record(r,'one_small'),r
        if r['a_E']=='1' and status!='excluded by one-line sieve':
            assert run.record(r,'pair'),r
    if status=='excluded by two-line sieve':
        primes=set(map(int,r['decisive_primes'].split()))
        S=[row for row in sieve.modular(run.rows(r,'pair')) if row[0] in primes]
        assert len(S)==len(primes) and not compatible_pairs(S),r
        paired+=1
for r in classes:
    ds=[z for z in dirs if z['d']==r['d']]
    assert len(ds)==int(r['directions'])==(3**int(r['a_E'])-1)//2
    if r['a_E']!='1' and r['status'].startswith('excluded'):
        assert all(z['status'].startswith('excluded') for z in ds)
print(len(classes),'classes,',len(dirs),'directions,',len(remaining),'remaining,',paired,'paired exclusions replayed')
