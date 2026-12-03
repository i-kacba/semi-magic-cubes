"""Deterministic independent line sample, with Hensel and deep-cusp constructions."""
from math import gcd
from random import Random

rng = Random(752901)
lines = {}


def add(a, b, c, category):
    g = gcd(a, b, c)
    a, b, c = a // g, b // g, c // g
    D = (a**3 - b**3 - c**3)**2 - 4 * (b*c)**3
    if a*b*c and D and abs(D) < 10**32:
        lines.setdefault((a, b, c), category)


for a, b, c in [(1, 1, 1), (1, 1, 2), (1, 1, -2), (2, 1, 7),
                (1+7**3, 1, 7**5), (1, -9, -8), (1, -4, 1), (1, -2, -1),
                (4, 1, 3), (3, 5, 2), (7, 17, 143), (1000, 1001, 1)]:
    add(a, b, c, 'edge')
for _ in range(520):
    add(*(rng.randint(-80, 80) for _ in range(3)), 'random')
for p in (5, 7, 13):
    for r in range(1, p):
        if r**3 % p != 1:
            continue
        for power in (1, 2, 3):
            roots = [r]
            for k in range(1, power):
                roots = [a + p**k*j for a in roots for j in range(p)
                         if ((a + p**k*j)**3 - 1) % p**(k+1) == 0]
            for a in roots:
                for n in range(-2, 3):
                    add(a + n*p**power, 1, p**(power+1), 'one-pole')
        for sign in (-1, 1):
            a = r
            target = (1 + sign*p**3)**2
            for k in range(1, 5):
                a = next(a + p**k*j for j in range(p)
                         if ((a + p**k*j)**3-target) % p**(k+1) == 0)
                for n in range(-2, 3):
                    add(a + n*p**(k+1), 1, p**2, 'unequal-three-pole')
for p, rmax in ((2, 7), (3, 4)):
    for r in range(1, rmax):
        for exponent in range(1, min(3*r, 9)+1):
            for j in (0, 1, 2):
                add(1 + p**exponent, (-1)**j, p**r*(2*j+1), 'small-prime')
        c = p**(2*r)
        target = (1+p**(3*r))**2
        roots = [1]
        for k in range(1, min(3*r+5, 15)):
            roots = [a + p**k*j for a in roots for j in range(p)
                     if ((a + p**k*j)**3-target) % p**(k+1) == 0]
            if k >= 3*r:
                for a in roots:
                    for n in range(-1, 2):
                        add(a + n*p**(k+1), 1, c, 'small-prime-cancellation')

# Unequal three-pole examples with V=12, so p does not divide d.
for p in (5, 7):
    found = set()
    for u in range(1, 21):
        if u % p == 0:
            continue
        for v in range(1, 16):
            if v % p == 0:
                continue
            b, c = u*u, (p*v)**2
            target = (u**3+(p*v)**3)**2
            for r in range(1, p):
                if (r**3-target) % p:
                    continue
                a = r
                for k in range(1, 9):
                    a = next(a + p**k*j for j in range(p)
                             if ((a + p**k*j)**3-target) % p**(k+1) == 0)
                modulus = p**9
                a = (a+modulus//2)%modulus-modulus//2
                category = (a-b)%p == 0
                if category not in found and (a**3-target) % (p*modulus):
                    count = len(lines)
                    add(a, b, c, 'unequal-three-pole-V12')
                    if len(lines)>count:
                        found.add(category)

for (a, b, c), category in lines.items():
    print(f'{a} {b} {c} {category}')
