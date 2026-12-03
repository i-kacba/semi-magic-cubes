"""Run one rectangle at a time with PARI/GP 2.17.4. The row/column pair order is 01, 02, 12."""
from fractions import Fraction as F
from itertools import combinations
import subprocess
import sys

pairs = list(combinations(range(3), 2))
roots = [[1, 1, 1], [1, F(2, 15), F(389010439, 3458106279)],
         [1, F(1, 10), F(14329251, 384234031)]]

def quotient(r, c):
    i, j = pairs[r]
    s, l = pairs[c]
    return F(roots[i][l] * roots[j][s]) / (roots[i][s] * roots[j][l])

for r in range(3):
    print("q row", r, *[quotient(r, c) for c in range(3)], flush=True)

r, c = map(int, sys.argv[1:3])
if (r, c) == (2, 2):
    sys.exit("bottom-right descent already attempted separately")
q = quotient(r, c)

# The change returned by ellminimalmodel takes points on the input curve to
# the minimal curve; use its inverse on every point returned by ellrank.
for side, b in [("minus", -4*(q**3-1)), ("plus", 4*q**3)]:
    print("rectangle", pairs[r], pairs[c], "q", q, side, flush=True)
    gp = f"""
default(nbthreads,1);
print("PARI version=",version());
b={b};
E=ellinit([0,9,0,6*b,b^2]); F=ellminimalmodel(E,&change);
print("torsion=",elltors(E));
print("minimal=",F[1..5]," rootno=",ellrootno(F));
report()={{my(R=ellrank(F),P,T=[0,b],W);print("rank=",R);for(i=1,#R[4],P=ellchangepointinv(R[4][i],change);if(!ellisoncurve(E,P),error("wrong change"));print("original=",P);for(a=1,5,for(j=0,2,W=elladd(E,ellmul(E,P,a),ellmul(E,T,j));if(#W==2 && W[1]<0,print("negative=",W);break(2)))))}};
iferr(report(),err,print("ellrank incomplete: ",err));
"""
    try:
        proc = subprocess.run(["gp", "-q", "-f", "-s", "128M"], text=True,
                              input=gp, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=12)
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
    except subprocess.TimeoutExpired as err:
        print((err.stdout or b"").decode(), end="")
        print("ellrank incomplete: 12-second limit", flush=True)
