"""Class-independent canonical-height floor from the fixed cubic's duplication bound."""
from fractions import Fraction as F
from math import gcd,isqrt

counts=0; tors=[]; smallest=None
for b in range(1,29):
    for a in range(-28,29):
        if gcd(a,b)!=1: continue
        z=start=F(a,b); seen=set()
        for j in range(5):
            if z==-F(1,4) or z in seen: tors.append(start); break
            seen.add(z); z=z*(z-2)**3/(4*z+1)**3
        else:
            bits=max(abs(z.numerator),z.denominator).bit_length()
            smallest=min(smallest or (bits,start),(bits,start)); counts+=1
assert set(tors)=={F(-1),F(0),F(2),F(-1,4)}
assert (smallest[0]-1)*692-3000 > 6*4**5*74
print('nonpreperiodic candidates checked',counts,'lowest fifth-iterate bit length',smallest)
print('recognized torsion values',tors,'uniform index cap',isqrt(407251000//74))
