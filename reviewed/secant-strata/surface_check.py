#!/usr/bin/env python3
"""Verify the simple-zero certificate for the cubic cover in ..011."""
p, omega, t = 31, 5, 11

def inv(x):
    return pow(x, -1, p)

assert (omega**2 + omega + 1) % p == 0
m = (1 + omega*t) * inv(1+t) % p
b = (omega*t-m) % p
L = (m**3-1) % p
x = (t-1-3*m*m*b*inv(L)) % p
y = (m*x+b) % p
F = (1+t**3+y**3) % p
dm = (omega-1)*inv((1+t)**2) % p
db = (omega-dm) % p
dL = 3*m*m*dm % p
dx = (1-3*((2*m*dm*b+m*m*db)*L-m*m*b*dL)*inv(L*L)) % p
dy = (dm*x+m*dx+db) % p
dF = (3*t*t+3*y*y*dy) % p
assert (m,b,L,x,y,F,dF) == (15,9,26,16,1,0,24)
print("Over F31: omega=5, t=11, F(t)=0, F'(t)=24.")
