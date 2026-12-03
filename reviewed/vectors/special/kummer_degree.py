"""Degree of the value map from the generic cross-difference gcd."""
from flint import nmod_mpoly_ctx
from kummer_models import parse_seed
import sys
def degree(forms,p):
    R=nmod_mpoly_ctx.get(('t','u'),p);t,u=R.gens()
    a=[sum(v*t**i for i,v in enumerate(f)) for f in forms]
    b=[sum(v*u**i for i,v in enumerate(f)) for f in forms]
    h=a[0]*b[1]-b[0]*a[1]
    for v,w in zip(a[2:],b[2:]):
        h=h.gcd(a[0]*w-b[0]*v)
        if h.total_degree()==1:break
    return h.degrees()[1]
if __name__=='__main__':
    for i,l in enumerate(open(sys.argv[1])):
        if l.startswith('seed '):
            q,g=parse_seed(l);print(i,*q,degree(g,q[0]))
